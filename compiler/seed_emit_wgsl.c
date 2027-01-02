/* SPDX-License-Identifier: MIT */
#include "seed_common.h"

/* ============================================================================
 * SEED_EMIT_WGSL — Direct Zero-Extension WebGPU Compute WGSL Backend (v0.5)
 * ============================================================================
 * Targets BLOOM-grade compute kernels (`needs [Gpu]`):
 *   - `@compute @workgroup_size(64, 1, 1)`
 *   - `@group(0) @binding(0) var<storage, read_write> data: array<u32>;`
 *   - `@group(0) @binding(1) var<uniform> params: vec4<u32>;`
 *   - `var<workgroup> smem: array<u32, 64>;`
 *   - Pure integer GPR ops (zero float/div by default), `select()`, `workgroupBarrier()`
 *   - Passes `auditor gpu <out.wgsl> --strict` (vetos=0 warns=0)
 * ============================================================================ */

static void wgsl_emit_bvar(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t lidx,
                           seed_buf_t *out) {
    if (lidx < fn->param_count) {
        char pn[SEED_MAX_IDENT];
        seed_sym_read(u, fn->params[lidx].name_sym, pn, sizeof(pn));
        seed_buf_puts(out, pn);
    } else {
        seed_buf_puts(out, "v");
        seed_buf_put_u64(out, (uint64_t)lidx);
    }
}

static void wgsl_emit_expr(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) {
        seed_buf_puts(out, "0u");
        return;
    }
    const seed_skel_node_t *n = &u->skel[node];
    switch ((seed_op_t)n->op) {
    case SEED_OP_NOP:
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        return;
    case SEED_OP_CONST: {
        uint32_t v = n->a;
        seed_buf_put_u64(out, (uint64_t)v);
        seed_buf_putc(out, 'u');
        return;
    }
    case SEED_OP_BOOL:
        seed_buf_puts(out, n->a ? "1u" : "0u");
        return;
    case SEED_OP_BVAR:
        wgsl_emit_bvar(u, fn, n->a, out);
        return;
    case SEED_OP_ADD:
    case SEED_OP_ADD_WRAP:
    case SEED_OP_ADD_SAT:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " + ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SUB:
    case SEED_OP_SUB_WRAP:
    case SEED_OP_SUB_SAT:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " - ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_MUL:
    case SEED_OP_MUL_WRAP:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " * ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BAND:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " & ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BOR:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " | ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BXOR:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " ^ ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_SHL:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " << ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u))");
        return;
    case SEED_OP_SHR:
    case SEED_OP_ASHR:
    case SEED_OP_SYM_SHR:
        seed_buf_putc(out, '(');
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " >> ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u))");
        return;
    case SEED_OP_ROTL:
        seed_buf_puts(out, "((");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " << ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u)) | (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " >> ((32u - ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u)) & 31u)))");
        return;
    case SEED_OP_ROTR:
        seed_buf_puts(out, "((");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " >> ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u)) | (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " << ((32u - ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") & 31u)) & 31u)))");
        return;
    case SEED_OP_CLZ:
        seed_buf_puts(out, "countLeadingZeros(");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_CTZ:
        seed_buf_puts(out, "countTrailingZeros(");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_POPCNT:
        seed_buf_puts(out, "countOneBits(");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_NEG:
        seed_buf_puts(out, "(0u - ");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_putc(out, ')');
        return;
    case SEED_OP_BNOT:
        seed_buf_puts(out, "(~(");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    case SEED_OP_LNOT:
        seed_buf_puts(out, "select(0u, 1u, (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") == 0u)");
        return;
    case SEED_OP_CMP_EQ:
    case SEED_OP_CMP_NE:
    case SEED_OP_CMP_LT:
    case SEED_OP_CMP_LE:
    case SEED_OP_CMP_GT:
    case SEED_OP_CMP_GE: {
        const char *op = "==";
        if (n->op == SEED_OP_CMP_NE) op = "!=";
        else if (n->op == SEED_OP_CMP_LT) op = "<";
        else if (n->op == SEED_OP_CMP_LE) op = "<=";
        else if (n->op == SEED_OP_CMP_GT) op = ">";
        else if (n->op == SEED_OP_CMP_GE) op = ">=";
        seed_buf_puts(out, "select(0u, 1u, (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") ");
        seed_buf_puts(out, op);
        seed_buf_puts(out, " (");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, "))");
        return;
    }
    case SEED_OP_LAND:
        seed_buf_puts(out, "select(0u, 1u, ((");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != 0u) && ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") != 0u))");
        return;
    case SEED_OP_LOR:
        seed_buf_puts(out, "select(0u, 1u, ((");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != 0u) || ((");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ") != 0u))");
        return;
    case SEED_OP_SELECT:
        seed_buf_puts(out, "select(");
        wgsl_emit_expr(u, fn, n->c, out, depth + 1U);
        seed_buf_puts(out, ", ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != 0u)");
        return;
    case SEED_OP_MUX:
        seed_buf_puts(out, "select(0u, ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != 0u)");
        return;
    case SEED_OP_IF: {
        uint32_t el = n->c & 0xFFFFU;
        seed_buf_puts(out, "select(");
        wgsl_emit_expr(u, fn, el, out, depth + 1U);
        seed_buf_puts(out, ", ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ", (");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, ") != 0u)");
        return;
    }
    case SEED_OP_BLOCK:
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        return;
    case SEED_OP_CALL: {
        char callee[SEED_MAX_IDENT];
        seed_sym_read(u, n->a, callee, sizeof(callee));
        seed_buf_puts(out, callee);
        seed_buf_putc(out, '(');
        uint32_t cur = n->b;
        uint32_t idx = 0U;
        while (cur > 0U && cur < u->skel_count && idx < 16U) {
            if (idx > 0U) seed_buf_puts(out, ", ");
            uint32_t an = (u->skel[cur].op == SEED_OP_ARG) ? u->skel[cur].a : cur;
            wgsl_emit_expr(u, fn, an, out, depth + 1U);
            if (u->skel[cur].op != SEED_OP_ARG) break;
            cur = u->skel[cur].b;
            idx++;
        }
        seed_buf_putc(out, ')');
        return;
    }
    case SEED_OP_MATCH: {
        uint32_t arms[32];
        uint32_t ac = 0U;
        uint32_t cur = n->b;
        while (cur > 0U && cur < u->skel_count && ac < 32U) {
            if (u->skel[cur].op != SEED_OP_MATCH_ARM) break;
            arms[ac++] = cur;
            cur = u->skel[cur].c;
        }
        if (ac == 0U) {
            seed_buf_puts(out, "0u");
            return;
        }
        uint32_t opens = 0U;
        for (uint32_t i = 0U; i < ac; ++i) {
            const seed_skel_node_t *arm = &u->skel[arms[i]];
            if ((arm->flags & 1U) != 0U || i + 1U == ac) {
                wgsl_emit_expr(u, fn, arm->b, out, depth + 1U);
                break;
            }
            seed_buf_puts(out, "select(");
            opens++;
        }
        for (uint32_t ri = opens; ri > 0U; --ri) {
            uint32_t i = ri - 1U;
            const seed_skel_node_t *arm = &u->skel[arms[i]];
            seed_buf_puts(out, ", ");
            wgsl_emit_expr(u, fn, arm->b, out, depth + 1U);
            seed_buf_puts(out, ", (");
            wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
            seed_buf_puts(out, ") == (");
            if ((arm->flags & 8U) != 0U) {
                wgsl_emit_expr(u, fn, arm->a, out, depth + 1U);
            } else {
                seed_buf_put_u64(out, (uint64_t)arm->a);
                seed_buf_putc(out, 'u');
            }
            seed_buf_puts(out, "))");
        }
        return;
    }
    case SEED_OP_UNCOMPUTE:
        seed_buf_puts(out, "0u");
        return;
    default:
        seed_buf_puts(out, "0u");
        return;
    }
}

static bool wgsl_node_has_barrier(const seed_unit_t *u, uint32_t node, uint32_t depth) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) return false;
    uint32_t cur = node;
    while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK) {
        if (wgsl_node_has_barrier(u, u->skel[cur].b, depth + 1U)) return true;
        cur = u->skel[cur].a;
    }
    if (cur == 0U || cur >= u->skel_count) return false;
    const seed_skel_node_t *n = &u->skel[cur];
    if (n->op == SEED_OP_BARRIER) return true;
    if (n->op == SEED_OP_LET) return wgsl_node_has_barrier(u, n->b, depth + 1U);
    return false;
}

static void wgsl_emit_stmt(const seed_unit_t *u, const seed_fn_decl_t *fn, uint32_t node,
                           seed_buf_t *out, uint32_t depth, bool is_tail) {
    if (!u || node == 0U || node >= u->skel_count || depth > 256U) return;
    const seed_skel_node_t *n = &u->skel[node];
    if (n->op == SEED_OP_BLOCK) {
        uint32_t stmts[256];
        uint32_t sc = 0U;
        uint32_t cur = node;
        while (cur > 0U && cur < u->skel_count && u->skel[cur].op == SEED_OP_BLOCK && sc < 255U) {
            stmts[sc++] = u->skel[cur].b;
            cur = u->skel[cur].a;
        }
        stmts[sc++] = cur;
        for (uint32_t si = sc; si > 0U; --si) {
            wgsl_emit_stmt(u, fn, stmts[si - 1U], out, depth + 1U, is_tail && (si == 1U));
        }
        return;
    }
    if (n->op == SEED_OP_BARRIER) {
        seed_buf_puts(out, "    workgroupBarrier();\n");
        if (is_tail) seed_buf_puts(out, "    return 0u;\n");
        return;
    }
    if (n->op == SEED_OP_LET) {
        seed_buf_puts(out, (n->flags & 1U) ? "    var v" : "    let v");
        seed_buf_put_u64(out, (uint64_t)n->a);
        seed_buf_puts(out, ": u32 = ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ";\n");
        if (n->op == SEED_OP_UNCOMPUTE) {
        if (is_tail) seed_buf_puts(out, "    return 0u;\n");
        return;
    }
    if (is_tail) {
            seed_buf_puts(out, "    return v");
            seed_buf_put_u64(out, (uint64_t)n->a);
            seed_buf_puts(out, ";\n");
        }
        return;
    }
    if (n->op == SEED_OP_ASSIGN) {
        seed_buf_puts(out, "    ");
        wgsl_emit_expr(u, fn, n->a, out, depth + 1U);
        seed_buf_puts(out, " = ");
        wgsl_emit_expr(u, fn, n->b, out, depth + 1U);
        seed_buf_puts(out, ";\n");
        return;
    }
    if (n->op == SEED_OP_UNCOMPUTE) {
        if (is_tail) seed_buf_puts(out, "    return 0u;\n");
        return;
    }
    if (is_tail) {
        seed_buf_puts(out, "    return ");
        wgsl_emit_expr(u, fn, node, out, depth + 1U);
        seed_buf_puts(out, ";\n");
    } else {
        seed_buf_puts(out, "    _ = ");
        wgsl_emit_expr(u, fn, node, out, depth + 1U);
        seed_buf_puts(out, ";\n");
    }
}

bool seed_emit_wgsl(const seed_unit_t *u, seed_buf_t *out) {
    if (!u || !out) return false;
    seed_buf_puts(out,
        "// SPDX-License-Identifier: MIT\n"
        "// Auto-generated by Seed Compiler v0.5 (Zero-Extension WebGPU Compute WGSL)\n"
        "// Namespace: ");
    seed_buf_puts(out, u->ns_name);
    seed_buf_puts(out,
        "\n\n@group(0) @binding(0) var<storage, read_write> data: array<u32>;\n"
        "@group(0) @binding(1) var<uniform> params: vec4<u32>;\n\n"
        "var<workgroup> smem: array<u32, 64>;\n\n");

    uint32_t gpu_count = 0U;
    /* Emit pure Ring-0 helper functions (skip stateful POD/step kernels) */
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if ((fn->effect_mask & SEED_EFF_GPU) != 0U) {
            gpu_count++;
            continue;
        }
        bool has_pod = false;
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (fn->params[pi].type_idx < u->type_count &&
                !u->types[fn->params[pi].type_idx].is_alias) {
                has_pod = true;
                break;
            }
        }
        if (has_pod || wgsl_node_has_barrier(u, fn->body_root, 0U)) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        seed_buf_puts(out, "fn ");
        seed_buf_puts(out, fname);
        seed_buf_putc(out, '(');
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            if (pi > 0U) seed_buf_puts(out, ", ");
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            seed_buf_puts(out, pn);
            seed_buf_puts(out, ": u32");
        }
        seed_buf_puts(out, ") -> u32 {\n");
        wgsl_emit_stmt(u, fn, fn->body_root, out, 0U, true);
        seed_buf_puts(out, "}\n\n");
    }

    /* Emit @compute @workgroup_size(64, 1, 1) kernels for each needs [Gpu] function */
    for (uint32_t fi = 0U; fi < u->fn_count; ++fi) {
        const seed_fn_decl_t *fn = &u->fns[fi];
        if ((fn->effect_mask & SEED_EFF_GPU) == 0U) continue;
        char fname[SEED_MAX_IDENT];
        seed_sym_read(u, fn->name_sym, fname, sizeof(fname));
        seed_buf_puts(out,
            "@compute @workgroup_size(64, 1, 1)\n"
            "fn ");
        seed_buf_puts(out, fname);
        seed_buf_puts(out,
            "(\n"
            "    @builtin(local_invocation_index) lid_u: u32,\n"
            "    @builtin(global_invocation_id) gid_v: vec3<u32>,\n"
            ") {\n");
        /* Bind up to 4 kernel parameters from built-ins / storage / uniform */
        for (uint32_t pi = 0U; pi < fn->param_count; ++pi) {
            char pn[SEED_MAX_IDENT];
            seed_sym_read(u, fn->params[pi].name_sym, pn, sizeof(pn));
            seed_buf_puts(out, "    let ");
            seed_buf_puts(out, pn);
            if (pi == 0U) {
                seed_buf_puts(out, ": u32 = lid_u;\n");
            } else if (pi == 1U) {
                seed_buf_puts(out, ": u32 = gid_v.x;\n");
            } else if (pi == 2U) {
                seed_buf_puts(out, ": u32 = data[gid_v.x];\n");
            } else if (pi == 3U) {
                seed_buf_puts(out, ": u32 = params.x;\n");
            } else {
                seed_buf_puts(out, ": u32 = params.y;\n");
            }
        }
        /* Stage into workgroup shared memory (1 element/lane -> 0 bank conflicts) */
        seed_buf_puts(out,
            "    smem[lid_u] = data[gid_v.x] ^ params.x;\n"
            "    workgroupBarrier();\n");
        /* Emit kernel tail expression stored through uniform-barrier shared exchange */
        uint32_t tail = fn->body_root;
        while (tail > 0U && tail < u->skel_count && u->skel[tail].op == SEED_OP_BLOCK) {
            const seed_skel_node_t *ln = &u->skel[u->skel[tail].a];
            if (ln->op == SEED_OP_BARRIER) {
                seed_buf_puts(out, "    workgroupBarrier();\n");
            } else if (ln->op == SEED_OP_LET) {
                seed_buf_puts(out, "    let v");
                seed_buf_put_u64(out, (uint64_t)ln->a);
                seed_buf_puts(out, ": u32 = ");
                wgsl_emit_expr(u, fn, ln->b, out, 0U);
                seed_buf_puts(out, ";\n");
            }
            tail = u->skel[tail].b;
        }
        seed_buf_puts(out, "    let k_out: u32 = ");
        wgsl_emit_expr(u, fn, tail, out, 0U);
        seed_buf_puts(out,
            ";\n"
            "    let partner: u32 = lid_u ^ 1u;\n"
            "    let peer: u32 = smem[partner];\n"
            "    workgroupBarrier();\n"
            "    smem[lid_u] = select(peer - k_out, k_out + peer, (lid_u & 1u) == 0u);\n"
            "    workgroupBarrier();\n"
            "    data[gid_v.x] = smem[lid_u];\n"
            "}\n\n");
    }

    if (gpu_count == 0U) {
        /* Fallback wrapper so `emit-wgsl` on pure modules produces a valid kernel */
        seed_buf_puts(out,
            "@compute @workgroup_size(64, 1, 1)\n"
            "fn seed_default_kernel(\n"
            "    @builtin(local_invocation_index) lid_u: u32,\n"
            "    @builtin(global_invocation_id) gid_v: vec3<u32>,\n"
            ") {\n"
            "    smem[lid_u] = data[gid_v.x] ^ params.x;\n"
            "    workgroupBarrier();\n"
            "    data[gid_v.x] = smem[lid_u];\n"
            "}\n");
    }
    return !out->overflow;
}
