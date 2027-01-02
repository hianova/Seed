/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_DIAG — Single-Line Agent Diagnostics (<= 25 tok/err), 0-Token Auto-Fix,
 *             and Compact Interface Catalog (`seed catalog --compact`)
 * ============================================================================ */

void seed_diag_format_agent(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) {
        return;
    }
    if (u->diag_count == 0U) {
        seed_buf_puts(out, "OK fns=");
        seed_buf_put_u64(out, (uint64_t)u->fn_count);
        seed_buf_puts(out, " types=");
        seed_buf_put_u64(out, (uint64_t)u->type_count);
        seed_buf_puts(out, " abi=");
        seed_buf_put_hex64(out, u->pod_abi_hash);
        seed_buf_putc(out, '\n');
        return;
    }
    for (uint32_t i = 0U; i < u->diag_count; ++i) {
        const seed_diag_t *d = &u->diags[i];
        seed_buf_putc(out, 'E');
        if (d->code < 1000U) {
            seed_buf_putc(out, '0');
        }
        seed_buf_put_u64(out, (uint64_t)d->code);
        seed_buf_putc(out, ' ');
        seed_buf_puts(out, d->subject);
        seed_buf_putc(out, ':');
        seed_buf_put_u64(out, (uint64_t)d->line);
        seed_buf_putc(out, ' ');
        seed_buf_puts(out, d->msg);
        seed_buf_puts(out, " | fix: ");
        seed_buf_puts(out, d->fix);
        seed_buf_putc(out, '\n');
    }
}

void seed_catalog_compact(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) {
        return;
    }
    seed_buf_puts(out, "# ");
    seed_buf_puts(out, u->ns_name);
    seed_buf_puts(out, " abi=");
    seed_buf_put_hex64(out, u->pod_abi_hash);
    seed_buf_putc(out, '\n');

    for (uint32_t i = 0U; i < u->type_count; ++i) {
        const seed_type_decl_t *td = &u->types[i];
        if (!td->is_pub && td->is_alias) {
            continue;
        }
        char tn[SEED_MAX_IDENT];
        seed_sym_read(u, td->name_sym, tn, sizeof(tn));
        seed_buf_puts(out, td->is_cell64 ? "cell64 " : (td->is_alias ? "type " : "struct "));
        seed_buf_puts(out, tn);
        if (!td->is_alias) {
            seed_buf_puts(out, " { size=");
            seed_buf_put_u64(out, (uint64_t)td->byte_size);
            seed_buf_puts(out, " align=");
            seed_buf_put_u64(out, (uint64_t)td->max_align);
            seed_buf_puts(out, " fields=");
            seed_buf_put_u64(out, (uint64_t)td->field_count);
            seed_buf_puts(out, " }");
        }
        seed_buf_putc(out, '\n');
    }

    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        const seed_fn_decl_t *fn = &u->fns[i];
        char fn_name[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fn_name, sizeof(fn_name));
        seed_buf_puts(out, fn->is_pub ? "pub fn " : "priv fn ");
        seed_buf_puts(out, fn_name);
        seed_buf_putc(out, '(');
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (pi > 0U) {
                seed_buf_puts(out, ", ");
            }
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            seed_buf_puts(out, pn);
            seed_buf_puts(out, ":w");
            uint32_t sl = fn->params[pi].slot_idx;
            seed_buf_put_u64(out, sl < u->slot_count ? (uint64_t)u->slots[sl].bit_width : 64U);
        }
        seed_buf_putc(out, ')');
        if (fn->effect_mask != 0U) {
            seed_buf_puts(out, " needs [");
            bool first = true;
            if (fn->effect_mask & SEED_EFF_OBSERVE) { seed_buf_puts(out, "Observe"); first = false; }
            if (fn->effect_mask & SEED_EFF_MAGIC) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "Magic(");
                seed_buf_put_u64(out, (uint64_t)fn->magic_cap);
                seed_buf_putc(out, ')');
                first = false;
            }
            if (fn->effect_mask & SEED_EFF_ENTROPY) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "Entropy");
                first = false;
            }
            if (fn->effect_mask & SEED_EFF_HOST_IO) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "HostIO");
                first = false;
            }
            if (fn->effect_mask & SEED_EFF_GPU) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "Gpu");
                first = false;
            }
            if (fn->effect_mask & SEED_EFF_ERASE) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "Erase(");
                seed_buf_put_u64(out, (uint64_t)fn->erase_cap);
                seed_buf_putc(out, ')');
                first = false;
            }
            if (fn->effect_mask & SEED_EFF_SCALE) {
                if (!first) seed_buf_puts(out, ",");
                seed_buf_puts(out, "Scale(");
                seed_buf_put_u64(out, (uint64_t)fn->scale_depth_max);
                seed_buf_putc(out, ')');
            }
            seed_buf_putc(out, ']');
        }
        seed_buf_puts(out, " #");
        seed_buf_put_hex64(out, fn->abi_hash);
        seed_buf_putc(out, '\n');
    }
}

/* 0-token deterministic auto-fix: pads under-sized cell64 structs with explicit
 * `pad: Vector<u8, N>` before the closing brace (preserving all source text). */
bool seed_fix_safe_source(const char *src, size_t src_len, seed_unit_t *tmp_u, seed_buf_t *out) {
    if (!src || !tmp_u || !out) {
        return false;
    }
    (void)seed_parse_source(tmp_u, src, src_len);
    (void)seed_air_check_and_erase(tmp_u);

    uint32_t target_pad = 0U;
    uint32_t target_line = 0U;
    for (uint32_t ti = 0U; ti < tmp_u->type_count; ++ti) {
        const seed_type_decl_t *td = &tmp_u->types[ti];
        if (td->is_cell64 && td->byte_size < 64U) {
            target_pad = 64U - td->byte_size;
            target_line = td->line;
            break;
        }
    }
    if (target_pad == 0U) {
        for (size_t i = 0U; i < src_len; ++i) {
            seed_buf_putc(out, src[i]);
        }
        return !out->overflow;
    }
    uint32_t line = 1U;
    bool inserted = false;
    for (size_t i = 0U; i < src_len; ++i) {
        char c = src[i];
        if (!inserted && line >= target_line && c == '}') {
            seed_buf_puts(out, "    pad: Vector<u8, ");
            seed_buf_put_u64(out, (uint64_t)target_pad);
            seed_buf_puts(out, ">\n");
            inserted = true;
        }
        if (c == '\n') {
            line++;
        }
        seed_buf_putc(out, c);
    }
    return !out->overflow;
}
