#include "vir_internal.h"

static void vir_bind_val_subs(Arena *arena, const MirModule *mod, const char *name, const VirVal *v,
                              const MirType *ty, int force_int, DxSubst *subs, uint32_t *sc) {
    DxSort ds;
    if (!v || !v->valid || !dx_sort_from_mir_type(ty, force_int, &ds)) return;
    DxNode *nd = arena_alloc(arena, sizeof(*nd));
    memset(nd, 0, sizeof(*nd));
    nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = v->sym; nd->sort = ds;
    if (v->is_scalar_arr) {
        nd->arr_elems = vir_clone_elems(arena, v);
        nd->arr_len = v->array_len;
    }
    if (v->is_slice && !v->is_stride && v->slice_base &&
        strcmp(v->slice_base, "(_ bv0 64)") != 0)
        nd->arr_base_off = v->slice_base;
    subs[(*sc)++] = (DxSubst){ .name = name, .expr = nd };
    if ((v->is_slice || v->is_vec) && v->slice_len) {
        DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
        DxNode *lnd = arena_alloc(arena, sizeof(*lnd));
        memset(lnd, 0, sizeof(*lnd));
        lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = v->slice_len; lnd->sort = ls;
        subs[(*sc)++] = (DxSubst){ .name = vir_fmt(arena, "%s__len", name), .expr = lnd };
    }
    if (v->is_struct && v->st && (mod || v->st_mod)) {
        uint32_t cur = 0;
        vir_struct_bind_leaves(arena, mod ? mod : v->st_mod, v->st, name, v, &cur, force_int, subs, sc);
    }
}

static uint32_t vir_val_sub_cap(const VirVal *v) {
    uint32_t c = 4u;
    if (v && v->is_struct && v->st) c += v->elem_count + 2u;
    if (v && v->is_scalar_arr) c += (uint32_t)v->array_len + 2u;
    return c;
}

static int build_env_subst_impl(Arena *arena, const MirModule *mod, const MirFunc *fn, const VirVal *vals,
                                int include_all_locals,
                                const uint32_t *extra_lids, uint32_t extra_cnt,
                                const char *ret_sym, int has_ret,
                                const VirVal *ret_val,
                                const MirType *ret_ty_override,
                                const char *const *post_syms,
                                const VirVal *post_vals,
                                VirArithMode mode,
                                DxVar **vars_out, uint32_t *vc_out,
                                DxSubst **subs_out, uint32_t *sc_out) {
    uint32_t lc = fn->local_count;
    uint32_t cap = 16u + extra_cnt * 2u;
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id;
        cap += 4u + ((lid < lc && vals) ? vir_val_sub_cap(&vals[lid]) : 0u);
        if (post_syms && post_syms[pi])
            cap += 4u + ((lid < lc && post_vals) ? vir_val_sub_cap(&post_vals[lid]) : 0u);
    }
    if (vals) {
        for (uint32_t li = 0; li < lc; ++li)
            cap += 2u + vir_val_sub_cap(&vals[li]);
    }
    if (has_ret)
        cap += 8u + (ret_val ? vir_val_sub_cap(ret_val) * 2u : 0u);
    DxVar *vars = arena_alloc(arena, sizeof(*vars) * cap);
    DxSubst *subs = arena_alloc(arena, sizeof(*subs) * cap);
    uint32_t vc = 0, sc = 0;
    int force_int = (mode == VIR_ARITH_MATH_INT);

    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        DxSort ds;
        if (!dx_sort_from_mir_type(fn->params[pi].type, force_int, &ds)) continue;
        vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ds, .mir_type = fn->params[pi].type };
        uint32_t lid = fn->params[pi].local_id;
        if (lid < lc && vals && vals[lid].valid)
            vir_bind_val_subs(arena, mod, fn->params[pi].name, &vals[lid], fn->params[pi].type, force_int, subs, &sc);
        if (post_syms && post_syms[pi]) {
            const char *pnm = vir_fmt(arena, "post_%s", fn->params[pi].name);
            if (post_vals && lid < lc && post_vals[lid].valid) {
                vir_bind_val_subs(arena, mod, pnm, &post_vals[lid], fn->params[pi].type, force_int, subs, &sc);
            } else {
                DxNode *nd = arena_alloc(arena, sizeof(*nd));
                memset(nd, 0, sizeof(*nd));
                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = post_syms[pi]; nd->sort = ds;
                subs[sc++] = (DxSubst){ .name = pnm, .expr = nd };
            }
        }
    }
    if (vals) {
        for (uint32_t li = 0; li < lc; ++li) {
            const MirLocal *loc = &fn->locals[li];
            int is_extra = 0;
            for (uint32_t ei = 0; ei < extra_cnt; ++ei)
                if (extra_lids[ei] == li) { is_extra = 1; break; }
            if (!is_extra) {
                if (!include_all_locals && !loc->is_global) continue;
                if (!loc->name || loc->is_temp || !vals[li].valid) continue;
            } else if (!loc->name || !vals[li].valid) continue;
            int dup = 0;
            for (uint32_t k = 0; k < vc; ++k) if (!strcmp(vars[k].name, loc->name)) { dup = 1; break; }
            if (dup) continue;
            DxSort ds;
            if (!dx_sort_from_mir_type(loc->type, force_int, &ds)) continue;
            vars[vc++] = (DxVar){ .name = loc->name, .sort = ds, .mir_type = loc->type };
            vir_bind_val_subs(arena, mod, loc->name, &vals[li], loc->type, force_int, subs, &sc);
        }
    }
    const MirType *eff_ret = ret_ty_override ? ret_ty_override : fn->ret_type;
    if (eff_ret && eff_ret->kind == MIR_TY_RESULT && (!ret_val || !ret_val->is_result))
        eff_ret = eff_ret->inner;
    if (has_ret && eff_ret && eff_ret->kind != MIR_TY_VOID) {
        DxSort rs;
        if (dx_sort_from_mir_type(eff_ret, force_int, &rs)) {
            int p_has_ret = 0;
            for (uint32_t pi2 = 0; pi2 < fn->param_count; ++pi2)
                if (fn->params[pi2].name && !strcmp(fn->params[pi2].name, "ret")) p_has_ret = 1;
            if (!p_has_ret) vars[vc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = eff_ret };
            vars[vc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = eff_ret };
            if (ret_val && ret_val->valid) {
                if (!p_has_ret) vir_bind_val_subs(arena, mod, "ret", ret_val, eff_ret, force_int, subs, &sc);
                vir_bind_val_subs(arena, mod, "return", ret_val, eff_ret, force_int, subs, &sc);
            } else {
                DxNode *nd = arena_alloc(arena, sizeof(*nd));
                memset(nd, 0, sizeof(*nd));
                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                if (!p_has_ret) subs[sc++] = (DxSubst){ .name = "ret", .expr = nd };
                subs[sc++] = (DxSubst){ .name = "return", .expr = nd };
            }
        }
    }
    *vars_out = vars; *vc_out = vc;
    *subs_out = subs; *sc_out = sc;
    return 1;
}

int build_env_subst_loop(Arena *arena, const MirFunc *fn, const VirVal *vals,
                         const VirLoop *lp, VirArithMode mode,
                         DxVar **vars_out, uint32_t *vc_out,
                         DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_impl(arena, lp && lp->in_loop ? NULL : NULL, fn, vals, 1,
                                lp ? lp->synth_var_lids : NULL, lp ? lp->synth_var_count : 0,
                                NULL, 0, NULL, NULL, NULL, NULL, mode, vars_out, vc_out, subs_out, sc_out);
}

int build_env_subst_res_val(Arena *arena, const MirFunc *fn, const VirVal *vals,
                            int include_all_locals,
                            const char *ret_sym, int has_ret,
                            const VirVal *ret_val,
                            const MirType *ret_ty_override,
                            const char *const *post_syms,
                            const VirVal *post_vals,
                            VirArithMode mode,
                            DxVar **vars_out, uint32_t *vc_out,
                            DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_impl(arena, NULL, fn, vals, include_all_locals, NULL, 0,
                                ret_sym, has_ret, ret_val, ret_ty_override,
                                post_syms, post_vals, mode, vars_out, vc_out, subs_out, sc_out);
}

int build_env_subst_res(Arena *arena, const MirFunc *fn, const VirVal *vals,
                        int include_all_locals,
                        const char *ret_sym, int has_ret,
                        const MirType *ret_ty_override,
                        const char *const *post_syms,
                        const VirVal *post_vals,
                        VirArithMode mode,
                        DxVar **vars_out, uint32_t *vc_out,
                        DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_res_val(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                                   NULL, ret_ty_override, post_syms, post_vals, mode,
                                   vars_out, vc_out, subs_out, sc_out);
}

int build_env_subst_ex(Arena *arena, const MirFunc *fn, const VirVal *vals,
                       int include_all_locals,
                       const char *ret_sym, int has_ret,
                       const char *const *post_syms,
                       const VirVal *post_vals,
                       VirArithMode mode,
                       DxVar **vars_out, uint32_t *vc_out,
                       DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_res(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                               NULL, post_syms, post_vals, mode, vars_out, vc_out, subs_out, sc_out);
}

int build_env_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                           int include_all_locals,
                           const char *ret_sym, int has_ret,
                           const char *const *post_syms,
                           VirArithMode mode,
                           DxVar **vars_out, uint32_t *vc_out,
                           DxSubst **subs_out, uint32_t *sc_out) {
    return build_env_subst_ex(arena, fn, vals, include_all_locals, ret_sym, has_ret,
                              post_syms, NULL, mode, vars_out, vc_out, subs_out, sc_out);
}

char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "false");
    dx_emit_smt(f, n, "v_", subs, sc);
    fclose(f);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

/* Measure expression lifted to signed 66-bit BV (in BV mode) or Int (in MATH_INT mode)
 * so unsigned u64 differences never wrap. */
char *vir_dx_to_measure_str_w(Arena *arena, VirArithMode mode, uint32_t mw,
                              const DxNode *n, const DxSubst *subs, uint32_t sc) {
    if (mode == VIR_ARITH_MATH_INT) return vir_dx_to_str(arena, n, subs, sc);
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return vir_fmt(arena, "(_ bv0 %u)", mw);
    dx_emit_smt_measure_w(f, n, mw, "v_", subs, sc);
    fclose(f);
    char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

char *vir_dx_to_measure_str(Arena *arena, VirArithMode mode,
                                   const DxNode *n, const DxSubst *subs, uint32_t sc) {
    return vir_dx_to_measure_str_w(arena, mode, 66u, n, subs, sc);
}

const char *measure_ge0(Arena *arena, VirArithMode mode, const char *m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(>= %s 0)", m)
               : vir_fmt(arena, "(bvsge %s (_ bv0 66))", m);
}

const char *measure_lt(Arena *arena, VirArithMode mode, const char *next_m, const char *cur_m) {
    return (mode == VIR_ARITH_MATH_INT)
               ? vir_fmt(arena, "(< %s %s)", next_m, cur_m)
               : vir_fmt(arena, "(bvslt %s %s)", next_m, cur_m);
}

void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
                   uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                   uint32_t width, int is_signed, uint32_t line, uint32_t col,
                   VirObKind kind, const char *operands_sig, const char *pc,
                   const VirVal *entry_vals, const VirVal *cur_vals,
                   const char *pred, uint32_t assume_mask) {
    VirObligation ob;
    memset(&ob, 0, sizeof(ob));
    ob.oid = vir_fmt(arena, "%s:bb%u:i%u:%s", fn->name, bi, ii, vir_ob_kind_name(kind));
    ob.kind = kind;
    ob.block_id = bi;
    ob.inst_idx = ii;
    ob.op = op;
    ob.sub_op = sub;
    ob.bit_width = width;
    ob.is_signed = is_signed;
    ob.line = line;
    ob.col = col;
    ob.operands_sig = arena_strdup(arena, operands_sig ? operands_sig : "");
    ob.path_cond = arena_strdup(arena, pc ? pc : "true");
    compute_state_digest(fn->local_count, entry_vals, cur_vals, ob.state_digest);
    ob.predicate = arena_strdup(arena, pred);
    ob.assumption_mask = assume_mask;
    ob.decl_limit = 0;
    ob.is_req_def = 0;
    memcpy(ob.mir_sha256, mir_sha, 65);
    ob.status = VIR_OB_UNRESOLVED;
    virobvec_push(obs, ob);
}

void add_ob_lim(Arena *arena, VirObVec *obs, uint32_t decl_limit,
                       const MirFunc *fn, const char mir_sha[65],
                       uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                       uint32_t width, int is_signed, uint32_t line, uint32_t col,
                       VirObKind kind, const char *operands_sig, const char *pc,
                       const VirVal *entry_vals, const VirVal *cur_vals,
                       const char *pred, uint32_t assume_mask) {
    add_ob(arena, obs, fn, mir_sha, bi, ii, op, sub, width, is_signed, line, col,
           kind, operands_sig, pc, entry_vals, cur_vals, pred, assume_mask);
    if (obs->count > 0) obs->items[obs->count - 1].decl_limit = decl_limit;
}

void push_vir_edge(Arena *arena, VirEdge **arr, uint32_t *cnt, uint32_t *cap,
                          uint32_t dst, uint32_t from_bb, const char *pc, uint32_t assume,
                          uint32_t lc, const VirVal *vals) {
    if (cnt[dst] == cap[dst]) {
        uint32_t nc = cap[dst] ? cap[dst] * 2 : 4;
        VirEdge *ne = arena_alloc(arena, sizeof(*ne) * nc);
        if (cnt[dst]) memcpy(ne, arr[dst], sizeof(*ne) * cnt[dst]);
        arr[dst] = ne;
        cap[dst] = nc;
    }
    VirVal *snap = lc ? arena_alloc(arena, sizeof(*snap) * lc) : NULL;
    if (lc) memcpy(snap, vals, sizeof(*snap) * lc);
    arr[dst][cnt[dst]++] = (VirEdge){ .from_bb = from_bb, .pc = pc, .assume = assume, .vals = snap };
}

int check_no_ghost_leak(const MirFunc *fn, const MirInst *in, uint32_t lc,
                               char *err_buf, size_t err_cap) {
    if (in->is_ghost) return 1;
    int dst_ghost = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc && fn->locals[in->dst_local].is_ghost);
    if (dst_ghost) return 1;
    if (in->has_src_path && in->src_path.root_local < lc && fn->locals[in->src_path.root_local].is_ghost) {
        snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into executable op in '%s'",
                 fn->locals[in->src_path.root_local].name ? fn->locals[in->src_path.root_local].name : "?", fn->name);
        return 0;
    }
    if (in->has_src2_path && in->src2_path.root_local < lc && fn->locals[in->src2_path.root_local].is_ghost) {
        snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into executable op in '%s'",
                 fn->locals[in->src2_path.root_local].name ? fn->locals[in->src2_path.root_local].name : "?", fn->name);
        return 0;
    }
    if (in->op == MIR_OP_CALL) {
        for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
            if (in->args[ai].path.root_local < lc && fn->locals[in->args[ai].path.root_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local '%s' leaked into call arg in '%s'",
                         fn->locals[in->args[ai].path.root_local].name ? fn->locals[in->args[ai].path.root_local].name : "?", fn->name);
                return 0;
            }
        }
    }
    return 1;
}

