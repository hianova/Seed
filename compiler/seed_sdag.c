/* SPDX-License-Identifier: MIT */
#include "seed_common.h"
#ifdef SEED_USE_SEED_SDAG
#include "../build/sdag_codec_gen.h"
#endif

/* ============================================================================
 * SEED_SDAG — Three-Fiber Binary Hash-Consed DAG Codec ("SDGR" & "SDGC")
 * ============================================================================
 * Flat, low-branch (low CtrlNL / low betti1) design matching spec/sdag_format.md.
 * Zero heap, zero division, zero floating-point, strict NSW-clean arithmetic.
 * ============================================================================ */

static uint64_t sdag_fnv1a64_bytes(const void *data, size_t n) {
#ifdef SEED_USE_SEED_SDAG
    seed_slice_u8_t s;
    s.ptr = (uint8_t *)(uintptr_t)data;
    s.len = (uint64_t)n;
    return seed_fn_sdag_fnv1a64(s);
#else
    return seed_fnv1a64(data, n);
#endif
}

static uint32_t sdag_crc32_bytes(const uint8_t *data, size_t n) {
#ifdef SEED_USE_SEED_SDAG
    if (!data) {
        return UINT32_C(0);
    }
    seed_slice_u8_t s;
    s.ptr = (uint8_t *)(uintptr_t)data;
    s.len = (uint64_t)n;
    return (uint32_t)seed_fn_sdag_crc32_ieee(s);
#else
    return seed_crc32_ieee(data, n);
#endif
}

static uint64_t sdag_zigzag_enc(int64_t v) {
#ifdef SEED_USE_SEED_SDAG
    return seed_fn_sdag_zigzag_enc((uint64_t)v);
#else
    uint64_t u = (uint64_t)v;
    uint64_t sign = UINT64_C(0) - (u >> 63U);
    return (u << 1U) ^ sign;
#endif
}

static int64_t sdag_zigzag_dec(uint64_t z) {
#ifdef SEED_USE_SEED_SDAG
    return (int64_t)seed_fn_sdag_zigzag_dec(z);
#else
    uint64_t half = z >> 1U;
    uint64_t mask = UINT64_C(0) - (z & UINT64_C(1));
    return (int64_t)(half ^ mask);
#endif
}

static bool sdag_leb_put(uint8_t *dst, size_t cap, size_t *pos, uint64_t v) {
#ifdef SEED_USE_SEED_SDAG
    seed_slice_u8_t s;
    s.ptr = dst;
    s.len = (uint64_t)cap;
    seed_pod_LebRes r = seed_fn_sdag_leb_put(s, (uint64_t)*pos, v);
    *pos = (size_t)r.next_pos;
    return r.ok != UINT64_C(0);
#else
    uint64_t x = v;
    for (uint32_t i = 0U; i < 10U; ++i) {
        if (*pos >= cap) {
            return false;
        }
        uint8_t b = (uint8_t)(x & UINT64_C(0x7F));
        x >>= 7U;
        if (x != UINT64_C(0)) {
            b |= UINT8_C(0x80);
        }
        dst[(*pos)++] = b;
        if (x == UINT64_C(0)) {
            return true;
        }
    }
    return false;
#endif
}

static bool sdag_leb_get(const uint8_t *src, size_t len, size_t *pos, uint64_t *out) {
#ifdef SEED_USE_SEED_SDAG
    seed_slice_u8_t s;
    s.ptr = (uint8_t *)(uintptr_t)src;
    s.len = (uint64_t)len;
    seed_pod_LebRes r = seed_fn_sdag_leb_get(s, (uint64_t)*pos);
    if (r.ok == UINT64_C(0)) {
        return false;
    }
    *pos = (size_t)r.next_pos;
    *out = r.val;
    return true;
#else
    uint64_t res = UINT64_C(0);
    uint32_t shift = 0U;
    for (uint32_t i = 0U; i < 10U; ++i) {
        if (*pos >= len) {
            return false;
        }
        uint8_t b = src[(*pos)++];
        res |= ((uint64_t)(b & UINT8_C(0x7F))) << shift;
        if ((b & UINT8_C(0x80)) == UINT8_C(0)) {
            *out = res;
            return true;
        }
        shift += 7U;
    }
    return false;
#endif
}

static bool sdag_delta_put_u32(uint8_t *dst, size_t cap, size_t *pos, uint32_t v, uint32_t *prev) {
    int64_t diff = (int64_t)(int32_t)(v - *prev);
    *prev = v;
    return sdag_leb_put(dst, cap, pos, sdag_zigzag_enc(diff));
}

static bool sdag_delta_get_u32(const uint8_t *src, size_t len, size_t *pos, uint32_t *out,
                               uint32_t *prev) {
    uint64_t z = UINT64_C(0);
    if (!sdag_leb_get(src, len, pos, &z)) {
        return false;
    }
    uint32_t val = *prev + (uint32_t)(int32_t)sdag_zigzag_dec(z);
    *prev = val;
    *out = val;
    return true;
}

void seed_sdag_compute_hashes(seed_unit_t *u) {
    if (!u) {
        return;
    }
    u->skel_hash = sdag_fnv1a64_bytes(u->skel, (size_t)u->skel_count * sizeof(seed_skel_node_t));
    u->slot_hash = sdag_fnv1a64_bytes(u->slots, (size_t)u->slot_count * sizeof(seed_slot_rec_t));
    uint64_t ph = UINT64_C(0xCBF29CE484222325);
    const uint64_t prime = UINT64_C(0x00000100000001B3);
    for (uint32_t i = 0U; i < u->type_count; ++i) {
        const seed_type_decl_t *t = &u->types[i];
        ph = (ph ^ (uint64_t)t->is_cell64) * prime;
        ph = (ph ^ (uint64_t)t->byte_size) * prime;
        ph = (ph ^ (uint64_t)t->field_count) * prime;
    }
    for (uint32_t i = 0U; i < u->fn_count; ++i) {
        seed_fn_decl_t *fn = &u->fns[i];
        uint64_t fh = UINT64_C(0xCBF29CE484222325);
        fh = (fh ^ (uint64_t)fn->effect_mask) * prime;
        fh = (fh ^ (uint64_t)fn->magic_cap) * prime;
        if ((fn->effect_mask & SEED_EFF_ERASE) != 0U) {
            fh = (fh ^ (uint64_t)fn->erase_cap) * prime;
        }
        if ((fn->effect_mask & SEED_EFF_SCALE) != 0U) {
            fh = (fh ^ (uint64_t)fn->scale_depth_max) * prime;
        }
        fh = (fh ^ (uint64_t)fn->param_count) * prime;
        if (fn->ret_slot < u->slot_count) {
            fh = (fh ^ sdag_fnv1a64_bytes(&u->slots[fn->ret_slot], sizeof(seed_slot_rec_t))) * prime;
        }
        fn->abi_hash = fh;
        ph = (ph ^ fh) * prime;
    }
    u->pod_abi_hash = ph;
}

static void sdag_write_hdr(uint8_t out[64], uint32_t magic, const seed_unit_t *u, uint32_t sym_len,
                           uint64_t payload_bytes, uint32_t crc) {
    uint16_t flags = (sym_len > 0U) ? (uint16_t)SEED_FLAG_SYMTAB : (uint16_t)0U;
#ifdef SEED_USE_SEED_SDAG
    seed_pod_SdagHdr h;
    h.magic = magic;
    h.version = (uint16_t)SEED_SDAG_VER;
    h.flags = flags;
    h.skel_count = u->skel_count;
    h.slot_count = u->slot_count;
    h.sym_bytes = sym_len;
    h.fn_count = u->fn_count;
    h.skel_hash = u->skel_hash;
    h.slot_hash = u->slot_hash;
    h.pod_abi_hash = u->pod_abi_hash;
    h.total_payload_bytes = payload_bytes;
    h.checksum_crc32 = crc;
    h.reserved = UINT32_C(0);
    seed_slice_u8_t dst;
    dst.ptr = out;
    dst.len = UINT64_C(64);
    (void)seed_fn_sdag_write_hdr(dst, &h);
#else
    seed_put_u32_le(out + 0U, magic);
    seed_put_u16_le(out + 4U, (uint16_t)SEED_SDAG_VER);
    seed_put_u16_le(out + 6U, flags);
    seed_put_u32_le(out + 8U, u->skel_count);
    seed_put_u32_le(out + 12U, u->slot_count);
    seed_put_u32_le(out + 16U, sym_len);
    seed_put_u32_le(out + 20U, u->fn_count);
    seed_put_u64_le(out + 24U, u->skel_hash);
    seed_put_u64_le(out + 32U, u->slot_hash);
    seed_put_u64_le(out + 40U, u->pod_abi_hash);
    seed_put_u64_le(out + 48U, payload_bytes);
    seed_put_u32_le(out + 56U, crc);
    seed_put_u32_le(out + 60U, UINT32_C(0));
#endif
}

size_t seed_sdag_encode_row(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym) {
    if (!u || !dst || cap < 64U) {
        return 0U;
    }
    uint32_t sym_len = include_sym ? u->sym_bytes : 0U;
    size_t skel_b = (size_t)u->skel_count * sizeof(seed_skel_node_t);
    size_t slot_b = (size_t)u->slot_count * sizeof(seed_slot_rec_t);
    size_t payload = skel_b + slot_b + (size_t)sym_len;
    if (64U + payload > cap) {
        return 0U;
    }
    size_t pos = 64U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        dst[pos + 0U] = u->skel[i].op;
        dst[pos + 1U] = u->skel[i].flags;
        seed_put_u16_le(dst + pos + 2U, u->skel[i].slot_idx);
        seed_put_u32_le(dst + pos + 4U, u->skel[i].a);
        seed_put_u32_le(dst + pos + 8U, u->skel[i].b);
        seed_put_u32_le(dst + pos + 12U, u->skel[i].c);
        pos += 16U;
    }
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        dst[pos + 0U] = u->slots[i].type_kind;
        dst[pos + 1U] = u->slots[i].bit_width;
        dst[pos + 2U] = u->slots[i].basis_ring;
        dst[pos + 3U] = 0U;
        seed_put_u16_le(dst + pos + 4U, (uint16_t)u->slots[i].scale_exp);
        seed_put_u16_le(dst + pos + 6U, u->slots[i].magic_cap);
        seed_put_u16_le(dst + pos + 8U, u->slots[i].effect_mask);
        seed_put_u16_le(dst + pos + 10U, 0U);
        seed_put_u32_le(dst + pos + 12U, u->slots[i].aux);
        pos += 16U;
    }
    if (sym_len > 0U) {
        seed_memcpy_s(dst + pos, u->syms, (size_t)sym_len);
        pos += (size_t)sym_len;
    }
    uint32_t crc = sdag_crc32_bytes(dst + 64U, payload);
    sdag_write_hdr(dst, SEED_SDGR_MAGIC, u, sym_len, (uint64_t)payload, crc);
    return pos;
}

bool seed_sdag_decode_row(const uint8_t *src, size_t len, seed_unit_t *out) {
    if (!src || !out || len < 64U) {
        return false;
    }
    uint32_t magic = seed_get_u32_le(src);
    uint32_t skel_n = seed_get_u32_le(src + 8U);
    uint32_t slot_n = seed_get_u32_le(src + 12U);
    uint32_t sym_n = seed_get_u32_le(src + 16U);
    uint64_t pay = seed_get_u64_le(src + 48U);
    uint32_t want_crc = seed_get_u32_le(src + 56U);
    if (magic != SEED_SDGR_MAGIC || skel_n > SEED_MAX_SKEL || slot_n > SEED_MAX_SLOTS ||
        sym_n > SEED_MAX_SYMS || 64U + pay != (uint64_t)len) {
        return false;
    }
    if (sdag_crc32_bytes(src + 64U, (size_t)pay) != want_crc) {
        return false;
    }
    size_t expect = ((size_t)skel_n * 16U) + ((size_t)slot_n * 16U) + (size_t)sym_n;
    if (expect != (size_t)pay) {
        return false;
    }
    size_t pos = 64U;
    out->skel_count = skel_n;
    out->slot_count = slot_n;
    out->sym_bytes = sym_n;
    out->fn_count = seed_get_u32_le(src + 20U);
    for (uint32_t i = 0U; i < skel_n; ++i) {
        out->skel[i].op = src[pos + 0U];
        out->skel[i].flags = src[pos + 1U];
        out->skel[i].slot_idx = (uint16_t)((uint32_t)src[pos + 2U] | ((uint32_t)src[pos + 3U] << 8U));
        out->skel[i].a = seed_get_u32_le(src + pos + 4U);
        out->skel[i].b = seed_get_u32_le(src + pos + 8U);
        out->skel[i].c = seed_get_u32_le(src + pos + 12U);
        pos += 16U;
    }
    for (uint32_t i = 0U; i < slot_n; ++i) {
        out->slots[i].type_kind = src[pos + 0U];
        out->slots[i].bit_width = src[pos + 1U];
        out->slots[i].basis_ring = src[pos + 2U];
        out->slots[i].pad0 = 0U;
        out->slots[i].scale_exp = (int16_t)((uint16_t)src[pos + 4U] | ((uint16_t)src[pos + 5U] << 8U));
        out->slots[i].magic_cap = (uint16_t)((uint32_t)src[pos + 6U] | ((uint32_t)src[pos + 7U] << 8U));
        out->slots[i].effect_mask = (uint16_t)((uint32_t)src[pos + 8U] | ((uint32_t)src[pos + 9U] << 8U));
        out->slots[i].pad1 = 0U;
        out->slots[i].aux = seed_get_u32_le(src + pos + 12U);
        pos += 16U;
    }
    if (sym_n > 0U) {
        seed_memcpy_s(out->syms, src + pos, (size_t)sym_n);
    }
    out->skel_hash = seed_get_u64_le(src + 24U);
    out->slot_hash = seed_get_u64_le(src + 32U);
    out->pod_abi_hash = seed_get_u64_le(src + 40U);
    return true;
}

static bool sdag_put_bytes(uint8_t *dst, size_t cap, size_t *pos, const void *src, size_t n) {
    if (*pos + n > cap) {
        return false;
    }
    if (n > 0U) {
        seed_memcpy_s(dst + *pos, src, n);
        *pos += n;
    }
    return true;
}

static bool sdag_get_bytes(const uint8_t *src, size_t len, size_t *pos, void *dst, size_t n) {
    if (*pos + n > len) {
        return false;
    }
    if (n > 0U) {
        seed_memcpy_s(dst, src + *pos, n);
        *pos += n;
    }
    return true;
}

size_t seed_sdag_encode_col_full(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym,
                                 bool include_decls) {
    if (!u || !dst || cap < 64U) {
        return 0U;
    }
    size_t pos = 64U;
    uint32_t prev = 0U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (pos >= cap) {
            return 0U;
        }
        dst[pos++] = u->skel[i].op;
    }
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (pos >= cap) {
            return 0U;
        }
        dst[pos++] = u->skel[i].flags;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, (uint32_t)u->skel[i].slot_idx, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, u->skel[i].a, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, u->skel[i].b, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->skel_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, u->skel[i].c, &prev)) {
            return 0U;
        }
    }
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (pos + 3U > cap) {
            return 0U;
        }
        dst[pos++] = u->slots[i].type_kind;
        dst[pos++] = u->slots[i].bit_width;
        dst[pos++] = u->slots[i].basis_ring;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, (uint32_t)(uint16_t)u->slots[i].scale_exp, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, (uint32_t)u->slots[i].magic_cap, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, (uint32_t)u->slots[i].effect_mask, &prev)) {
            return 0U;
        }
    }
    prev = 0U;
    for (uint32_t i = 0U; i < u->slot_count; ++i) {
        if (!sdag_delta_put_u32(dst, cap, &pos, u->slots[i].aux, &prev)) {
            return 0U;
        }
    }
    uint32_t sym_len = include_sym ? u->sym_bytes : 0U;
    if (!sdag_put_bytes(dst, cap, &pos, u->syms, (size_t)sym_len)) {
        return 0U;
    }
    if (include_decls) {
        /* Save slot pad0 (element type for Vector<T, N>) */
        for (uint32_t i = 0U; i < u->slot_count; ++i) {
            if (pos >= cap) return 0U;
            dst[pos++] = u->slots[i].pad0;
        }
        uint64_t nslen = (uint64_t)seed_strlen(u->ns_name);
        if (!sdag_leb_put(dst, cap, &pos, nslen) ||
            !sdag_put_bytes(dst, cap, &pos, u->ns_name, (size_t)nslen)) {
            return 0U;
        }
        if (!sdag_leb_put(dst, cap, &pos, (uint64_t)u->type_count)) return 0U;
        for (uint32_t ti = 0U; ti < u->type_count; ++ti) {
            const seed_type_decl_t *td = &u->types[ti];
            if (!sdag_leb_put(dst, cap, &pos, (uint64_t)td->name_sym) ||
                !sdag_put_bytes(dst, cap, &pos, &td->is_pub, 1U) ||
                !sdag_put_bytes(dst, cap, &pos, &td->is_cell64, 1U) ||
                !sdag_put_bytes(dst, cap, &pos, &td->is_alias, 1U) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)td->field_count) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)td->alias_slot)) {
                return 0U;
            }
            for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
                const seed_field_t *f = &td->fields[fi];
                if (!sdag_leb_put(dst, cap, &pos, (uint64_t)f->name_sym) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->type_kind, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->bit_width, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->elem_kind, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->elem_width, 1U) ||
                    !sdag_leb_put(dst, cap, &pos, sdag_zigzag_enc((int64_t)f->scale_exp)) ||
                    !sdag_leb_put(dst, cap, &pos, (uint64_t)f->array_len) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->is_secret, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->is_uniform, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &f->is_lane, 1U)) {
                    return 0U;
                }
            }
        }
        if (!sdag_leb_put(dst, cap, &pos, (uint64_t)u->fn_count)) return 0U;
        for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
            const seed_fn_decl_t *fn = &u->fns[fi];
            if (!sdag_leb_put(dst, cap, &pos, (uint64_t)fn->name_sym) ||
                !sdag_put_bytes(dst, cap, &pos, &fn->is_pub, 1U) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->effect_mask) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->magic_cap) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->magic_used) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->param_count) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->ret_slot) ||
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->body_root)) {
                return 0U;
            }
            if ((fn->effect_mask & SEED_EFF_ERASE) != 0U &&
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->erase_cap)) {
                return 0U;
            }
            if ((fn->effect_mask & SEED_EFF_SCALE) != 0U &&
                !sdag_leb_put(dst, cap, &pos, (uint64_t)fn->scale_depth_max)) {
                return 0U;
            }
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                const seed_param_t *p = &fn->params[pi];
                if (!sdag_leb_put(dst, cap, &pos, (uint64_t)p->name_sym) ||
                    !sdag_leb_put(dst, cap, &pos, (uint64_t)p->slot_idx) ||
                    !sdag_leb_put(dst, cap, &pos, (uint64_t)p->type_idx) ||
                    !sdag_put_bytes(dst, cap, &pos, &p->is_mut, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &p->is_secret, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &p->is_uniform, 1U) ||
                    !sdag_put_bytes(dst, cap, &pos, &p->is_lane, 1U)) {
                    return 0U;
                }
            }
        }
    }
    size_t pay = pos - 64U;
    uint32_t crc = sdag_crc32_bytes(dst + 64U, pay);
    sdag_write_hdr(dst, SEED_SDGC_MAGIC, u, sym_len, (uint64_t)pay, crc);
    if (include_decls) {
        uint16_t fl = (uint16_t)((sym_len > 0U ? SEED_FLAG_SYMTAB : 0U) | SEED_FLAG_DECLS);
        seed_put_u16_le(dst + 6U, fl);
    }
    return pos;
}

size_t seed_sdag_encode_col(const seed_unit_t *u, uint8_t *dst, size_t cap, bool include_sym) {
    return seed_sdag_encode_col_full(u, dst, cap, include_sym, false);
}

bool seed_sdag_decode_col_full(const uint8_t *src, size_t len, seed_unit_t *out) {
    if (!src || !out || len < 64U) {
        return false;
    }
    uint32_t magic = seed_get_u32_le(src);
    uint16_t flags = (uint16_t)((uint32_t)src[6] | ((uint32_t)src[7] << 8U));
    uint32_t skel_n = seed_get_u32_le(src + 8U);
    uint32_t slot_n = seed_get_u32_le(src + 12U);
    uint32_t sym_n = seed_get_u32_le(src + 16U);
    uint64_t pay = seed_get_u64_le(src + 48U);
    uint32_t want_crc = seed_get_u32_le(src + 56U);
    if (magic != SEED_SDGC_MAGIC || skel_n > SEED_MAX_SKEL || slot_n > SEED_MAX_SLOTS ||
        sym_n > SEED_MAX_SYMS || 64U + pay != (uint64_t)len) {
        return false;
    }
    if (sdag_crc32_bytes(src + 64U, (size_t)pay) != want_crc) {
        return false;
    }
    seed_memset_s(out, 0U, sizeof(*out));
    size_t pos = 64U;
    uint32_t prev = 0U;
    uint32_t tmp = 0U;
    out->skel_count = skel_n;
    out->slot_count = slot_n;
    out->sym_bytes = sym_n;
    out->fn_count = seed_get_u32_le(src + 20U);
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (pos >= len) return false;
        out->skel[i].op = src[pos++];
    }
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (pos >= len) return false;
        out->skel[i].flags = src[pos++];
    }
    prev = 0U;
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &tmp, &prev)) return false;
        out->skel[i].slot_idx = (uint16_t)tmp;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &out->skel[i].a, &prev)) return false;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &out->skel[i].b, &prev)) return false;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < skel_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &out->skel[i].c, &prev)) return false;
    }
    for (uint32_t i = 0U; i < slot_n; ++i) {
        if (pos + 3U > len) return false;
        out->slots[i].type_kind = src[pos++];
        out->slots[i].bit_width = src[pos++];
        out->slots[i].basis_ring = src[pos++];
        out->slots[i].pad0 = 0U;
        out->slots[i].pad1 = 0U;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < slot_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &tmp, &prev)) return false;
        out->slots[i].scale_exp = (int16_t)(uint16_t)tmp;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < slot_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &tmp, &prev)) return false;
        out->slots[i].magic_cap = (uint16_t)tmp;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < slot_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &tmp, &prev)) return false;
        out->slots[i].effect_mask = (uint16_t)tmp;
    }
    prev = 0U;
    for (uint32_t i = 0U; i < slot_n; ++i) {
        if (!sdag_delta_get_u32(src, len, &pos, &out->slots[i].aux, &prev)) return false;
    }
    if (!sdag_get_bytes(src, len, &pos, out->syms, (size_t)sym_n)) {
        return false;
    }
    if ((flags & SEED_FLAG_DECLS) != 0U) {
        uint64_t v = 0U;
        for (uint32_t i = 0U; i < slot_n; ++i) {
            if (pos >= len) return false;
            out->slots[i].pad0 = src[pos++];
        }
        if (!sdag_leb_get(src, len, &pos, &v) || v >= SEED_MAX_IDENT ||
            !sdag_get_bytes(src, len, &pos, out->ns_name, (size_t)v)) {
            return false;
        }
        out->ns_name[v] = '\0';
        if (!sdag_leb_get(src, len, &pos, &v) || v > SEED_MAX_TYPES) return false;
        out->type_count = (uint32_t)v;
        for (uint32_t ti = 0U; ti < out->type_count; ++ti) {
            seed_type_decl_t *td = &out->types[ti];
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            td->name_sym = (uint32_t)v;
            if (!sdag_get_bytes(src, len, &pos, &td->is_pub, 1U) ||
                !sdag_get_bytes(src, len, &pos, &td->is_cell64, 1U) ||
                !sdag_get_bytes(src, len, &pos, &td->is_alias, 1U)) {
                return false;
            }
            if (!sdag_leb_get(src, len, &pos, &v) || v > SEED_MAX_FIELDS) return false;
            td->field_count = (uint32_t)v;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            td->alias_slot = (uint32_t)v;
            for (uint32_t fi = 0U; fi < td->field_count; ++fi) {
                seed_field_t *f = &td->fields[fi];
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                f->name_sym = (uint32_t)v;
                if (!sdag_get_bytes(src, len, &pos, &f->type_kind, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &f->bit_width, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &f->elem_kind, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &f->elem_width, 1U)) {
                    return false;
                }
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                f->scale_exp = (int16_t)sdag_zigzag_dec(v);
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                f->array_len = (uint32_t)v;
                if (!sdag_get_bytes(src, len, &pos, &f->is_secret, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &f->is_uniform, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &f->is_lane, 1U)) {
                    return false;
                }
            }
        }
        if (!sdag_leb_get(src, len, &pos, &v) || v > SEED_MAX_FNS) return false;
        out->fn_count = (uint32_t)v;
        for (uint32_t fi = 0U; fi < out->fn_count; ++fi) {
            seed_fn_decl_t *fn = &out->fns[fi];
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->name_sym = (uint32_t)v;
            if (!sdag_get_bytes(src, len, &pos, &fn->is_pub, 1U)) return false;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->effect_mask = (uint16_t)v;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->magic_cap = (uint16_t)v;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->magic_used = (uint16_t)v;
            if (!sdag_leb_get(src, len, &pos, &v) || v > SEED_MAX_PARAMS) return false;
            fn->param_count = (uint32_t)v;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->ret_slot = (uint32_t)v;
            if (!sdag_leb_get(src, len, &pos, &v)) return false;
            fn->body_root = (uint32_t)v;
            if ((fn->effect_mask & SEED_EFF_ERASE) != 0U) {
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                fn->erase_cap = (uint32_t)v;
            }
            if ((fn->effect_mask & SEED_EFF_SCALE) != 0U) {
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                fn->scale_depth_max = (uint8_t)v;
                fn->scale_param_idx = 0xFFU;
            }
            for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
                seed_param_t *p = &fn->params[pi];
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                p->name_sym = (uint32_t)v;
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                p->slot_idx = (uint32_t)v;
                if (!sdag_leb_get(src, len, &pos, &v)) return false;
                p->type_idx = (uint32_t)v;
                if (!sdag_get_bytes(src, len, &pos, &p->is_mut, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &p->is_secret, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &p->is_uniform, 1U) ||
                    !sdag_get_bytes(src, len, &pos, &p->is_lane, 1U)) {
                    return false;
                }
            }
        }
    }
    if (pos != len) {
        return false;
    }
    out->skel_hash = seed_get_u64_le(src + 24U);
    out->slot_hash = seed_get_u64_le(src + 32U);
    out->pod_abi_hash = seed_get_u64_le(src + 40U);
    return true;
}

bool seed_sdag_decode_col(const uint8_t *src, size_t len, seed_unit_t *out) {
    return seed_sdag_decode_col_full(src, len, out);
}
