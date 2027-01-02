#include "vir_internal.h"

static void vir_invalidate_slice_deps(VirVal *vals, uint32_t lc, uint32_t root_local, uint32_t skip_local) {
    for (uint32_t i = 0; i < lc; ++i) {
        if (i == skip_local) continue;
        if (vals[i].is_slice && vals[i].slice_src_local != MIR_NO_LOCAL &&
            (root_local == UINT32_MAX || vals[i].slice_src_local == root_local)) {
            memset(&vals[i], 0, sizeof(vals[i]));
        }
    }
}

/* =========================================================================
 * Primary Lowering Pass (vir_lower_func -> VirFunc + SMT decls + VirObs)
 * ========================================================================= */
int vir_lower_func(Arena *arena, const MirModule *mod, const MirFunc *fn,
                   VirArithMode mode, VirFunc *out_vf, char *err_buf, size_t err_cap) {
    if (!mod || !fn || fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir: function '%s' has no MIR body", fn ? fn->name : "?");
        return 0;
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    int check_no_abort = vir_func_eff_no_abort(mod, fn);
    int uses_arrays = 0;
    for (uint32_t li = 0; li < lc; ++li) {
        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const MirEnum *en = NULL;
        const MirType *lt = fn->locals[li].type;
        if (fn->locals[li].is_global) {
            if (vir_array_info(lt, &al, &w, &sgn, &ib)) {
                if (mode == VIR_ARITH_MATH_INT) {
                    snprintf(err_buf, err_cap, "vir: array global '%s' requires VIR_ARITH_BV",
                             fn->locals[li].name ? fn->locals[li].name : "?");
                    return 0;
                }
                if (al > VIR_SCALAR_ARR_MAX) uses_arrays = 1;
            } else if (!vir_scalar_info_ex(lt, &w, &sgn, &ib, &isf) || isf) {
                snprintf(err_buf, err_cap, "vir: non-scalar global '%s' unsupported in VIR",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            continue;
        }
        if (vir_array_info(lt, &al, &w, &sgn, &ib)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: fixed array '%s' requires VIR_ARITH_BV (QF_ABV)",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            if (al > VIR_SCALAR_ARR_MAX) uses_arrays = 1;
        } else if (vir_slice_info(lt, &w, &sgn, &ib) ||
                   vir_stride_info(lt, &w, &sgn, &ib) ||
                   vir_vec_info(lt, &w, &sgn, &ib)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: slice/stride/vec '%s' requires VIR_ARITH_BV (QF_ABV)",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            uses_arrays = 1;
        } else if (vir_opaque_seq_info(lt, NULL)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: slice/vec '%s' requires VIR_ARITH_BV",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
        } else if (vir_struct_info(mod, lt, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir: struct '%s' requires VIR_ARITH_BV",
                         fn->locals[li].name ? fn->locals[li].name : "?");
                return 0;
            }
            uint32_t nl = vir_struct_leaf_count(mod, st, 0);
            for (uint32_t k = 0; k < nl; ++k) {
                const MirType *lft = NULL;
                if (vir_struct_leaf_type(mod, st, k, &lft, 0) &&
                    (vir_array_info(lft, NULL, NULL, NULL, NULL) ||
                     vir_slice_info(lft, NULL, NULL, NULL) ||
                     vir_stride_info(lft, NULL, NULL, NULL) ||
                     vir_vec_info(lft, NULL, NULL, NULL))) {
                    uses_arrays = 1; break;
                }
            }
        } else if (vir_enum_info(mod, lt, &en)) {
            /* General scalar-payload enum supported. */
        } else if (vir_res_ty_supported(mod, lt, mode)) {
            uint32_t rw = 0; int rs = 0, rb = 0; uint64_t ral = 0;
            if (vir_slice_info(lt->inner, &rw, &rs, &rb) ||
                vir_stride_info(lt->inner, &rw, &rs, &rb) ||
                vir_slice_info(lt->error, &rw, &rs, &rb) ||
                vir_stride_info(lt->error, &rw, &rs, &rb) ||
                (vir_array_info(lt->inner, &ral, &rw, &rs, &rb) && ral > VIR_SCALAR_ARR_MAX) ||
                (vir_array_info(lt->error, &ral, &rw, &rs, &rb) && ral > VIR_SCALAR_ARR_MAX))
                uses_arrays = 1;
        } else if (vir_opt_ty_supported(mod, lt, mode)) {
            uint32_t rw = 0; int rs = 0, rb = 0; uint64_t ral = 0;
            if (vir_slice_info(lt->inner, &rw, &rs, &rb) ||
                vir_stride_info(lt->inner, &rw, &rs, &rb) ||
                (vir_array_info(lt->inner, &ral, &rw, &rs, &rb) && ral > VIR_SCALAR_ARR_MAX))
                uses_arrays = 1;
        } else if (vir_is_opaque_local_ty_mod(mod, lt)) {
            /* Tracked as opaque/invalid unless lowered by a modeled op. */
        } else if (!vir_scalar_info_ex(lt, &w, &sgn, &ib, &isf)) {
            snprintf(err_buf, err_cap, "vir: non-scalar local '%s' unsupported in M2 subset",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        } else if (isf && mode == VIR_ARITH_MATH_INT) {
            snprintf(err_buf, err_cap, "vir: floating-point local '%s' requires VIR_ARITH_BV",
                     fn->locals[li].name ? fn->locals[li].name : "?");
            return 0;
        }
    }
    int depth_acyclic = 1;
    if (fn->assurance.max_depth > 0) {
        uint32_t nf = 0; for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
        const MirFunc **stk = calloc(nf ? nf + 1 : 1, sizeof(*stk));
        unsigned long long dmax = 0;
        depth_acyclic = vir_static_call_depth(mod, fn, stk, 0, &dmax);
        free(stk);
        if (depth_acyclic && dmax > fn->assurance.max_depth) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' static call depth %llu exceeds @max_depth(%llu)",
                     fn->name, dmax, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && (!fn->decreases_expr || !fn->decreases_expr[0] ||
                               strchr(fn->decreases_expr, ',') != NULL)) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) requires a single integer @decreases(...)",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && fn->assurance.max_depth < 2u) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) requires at least 2 live frames",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
        if (!depth_acyclic && fn->assurance.max_depth > (1ULL << 62)) {
            snprintf(err_buf, err_cap,
                     "vir: '%s' recursive @max_depth(%llu) exceeds 62-bit measure bound",
                     fn->name, fn->assurance.max_depth);
            return 0;
        }
    }

    VirLoop *loops = NULL; uint32_t lcnt = 0;
    find_vir_loops(arena, fn, &loops, &lcnt);
    for (uint32_t i = 0; i < lcnt; ++i) {
        if (!loops[i].inv_expr || !loops[i].inv_expr[0]) {
            snprintf(err_buf, err_cap, "vir: loop at bb%u in '%s' requires explicit @invariant(...)",
                     loops[i].header_bb, fn->name);
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_with_loops(fn, loops, lcnt, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);
    StrArr decls = {0};
    VirObVec obs = {0};
    struct { const char *prev_arr, *next_arr, *lo_sym, *hi_sym; int is_full; const char *full_len; } *sp_edges = NULL;
    uint32_t sp_cnt = 0, sp_cap = 0;
    struct { const char *arr_sym, *base_sym, *len_sym, *needle_sym, *res_sym, *pc_sym; int is_contains; int is_find; } *sc_snaps = NULL;
    uint32_t sc_cnt = 0, sc_cap = 0;
    unsigned char *mut_loan = lc ? arena_alloc(arena, lc) : NULL;
    if (lc) memset(mut_loan, 0, lc);
    uint32_t seq = 0, aseq = 0;
    uint32_t base_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    VirVal *entry_vals = lc ? arena_alloc(arena, sizeof(*entry_vals) * lc) : NULL;
    if (lc) memset(entry_vals, 0, sizeof(*entry_vals) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id, w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const MirEnum *en = NULL;
        const MirType *pty = fn->params[pi].type;
        const char *ps = vir_fmt(arena, "v_%s", fn->params[pi].name);
        if (lid < lc && vir_array_info(pty, &al, &w, &sgn, &ib)) {
            if (al <= VIR_SCALAR_ARR_MAX) {
                VirVal av = { .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                              .is_array = 1, .is_scalar_arr = 1, .array_len = al, .valid = 1 };
                vir_val_alloc_elems(arena, &av, (uint32_t)al);
                for (uint64_t k = 0; k < al; ++k) {
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", ps, (unsigned long long)k);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                av.elems[k], vir_sort_str(arena, mode, w, ib)));
                }
                entry_vals[lid] = av;
            } else {
                entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                                            .is_array = 1, .array_len = al, .valid = 1 };
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_arr_sort_str(arena, w, ib)));
            }
            continue;
        }
        if (lid < lc && vir_struct_info(mod, pty, &st)) {
            uint32_t nl = vir_struct_leaf_count(mod, st, 0), cur = 0;
            VirVal sv = { .sym = ps, .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
            vir_val_alloc_elems(arena, &sv, nl);
            vir_struct_init_leaf_syms(arena, mod, st, ps, &sv, &cur, mode, &decls, 1);
            entry_vals[lid] = sv;
            if (fn->params[pi].mode != MIR_MODE_OUT && vir_struct_has_inv(st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, st, &sv, mode, &ipred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                if (ipred) {
                    strarr_push(&decls, vir_fmt(arena, "(assert %s)", ipred));
                    base_assume |= VIR_ASSUME_STRUCT_INV;
                }
            }
            continue;
        }
        if (lid < lc && (vir_slice_info(pty, &w, &sgn, &ib) ||
                         vir_stride_info(pty, &w, &sgn, &ib) ||
                         vir_vec_info(pty, &w, &sgn, &ib))) {
            int is_v = (pty->kind == MIR_TY_VEC);
            int is_st_v = (pty->kind == MIR_TY_STRIDE);
            const char *lsym = vir_fmt(arena, "%s__len", ps);
            const char *csym = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL;
            const char *stps = is_st_v ? vir_fmt(arena, "%s__step", ps) : NULL;
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_arr_sort_str(arena, w, ib)));
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", lsym));
            strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", lsym));
            if (is_v) {
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", csym));
                strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", csym, lsym));
            }
            if (is_st_v) {
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", stps));
                strarr_push(&decls, vir_fmt(arena, "(assert (distinct %s (_ bv0 64)))", stps));
            }
            entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib,
                                        .is_slice = 1, .is_stride = is_st_v, .is_vec = is_v,
                                        .slice_len = lsym, .slice_base = "(_ bv0 64)",
                                        .stride_step = stps, .vec_cap = csym,
                                        .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            continue;
        }
        if (lid < lc && vir_opaque_seq_info(pty, NULL)) {
            int is_v = (pty->kind == MIR_TY_VEC);
            const char *lsym = vir_fmt(arena, "%s__len", ps);
            const char *csym = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL;
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", lsym));
            strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", lsym));
            if (is_v) {
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", csym));
                strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", csym, lsym));
            }
            entry_vals[lid] = (VirVal){ .sym = vir_fmt(arena, "%s__opq", ps), .is_slice = 1, .is_opaque_elem = 1,
                                        .is_vec = is_v, .slice_len = lsym, .slice_base = "(_ bv0 64)",
                                        .vec_cap = csym, .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            continue;
        }
        if (lid < lc && vir_enum_info(mod, pty, &en)) {
            uint32_t max_p = 0;
            for (uint32_t vi = 0; vi < en->variant_count; ++vi)
                if (en->variants[vi].payload_count > max_p) max_p = en->variants[vi].payload_count;
            VirVal ev = { .sym = ps, .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, 64, 0)));
            if (max_p) {
                vir_val_alloc_elems(arena, &ev, max_p);
                for (uint32_t k = 0; k < max_p; ++k) {
                    ev.elems[k] = vir_fmt(arena, "%s__p%u", ps, k);
                    const MirType *pt0 = NULL;
                    for (uint32_t vi = 0; vi < en->variant_count; ++vi)
                        if (k < en->variants[vi].payload_count) { pt0 = en->variants[vi].payload_types[k]; break; }
                    uint32_t pw = 64; int pb = 0;
                    if (pt0) vir_scalar_info_ex(pt0, &pw, NULL, &pb, NULL);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                ev.elems[k], vir_sort_str(arena, mode, pw, pb)));
                }
            }
            entry_vals[lid] = ev;
            continue;
        }
        if (lid < lc && vir_is_opaque_local_ty_mod(mod, pty)) {
            continue;
        }
        if (lid >= lc || !vir_scalar_info_ex(pty, &w, &sgn, &ib, &isf)) {
            free(decls.items); free(obs.items);
            snprintf(err_buf, err_cap, "vir: unsupported param in '%s'", fn->name);
            return 0;
        }
        entry_vals[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, w, ib)));
        if (mode == VIR_ARITH_MATH_INT && !ib) {
            if (sgn) {
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                            vir_smt_signed_min(arena, w), ps, ps, vir_smt_signed_max(arena, w)));
            } else {
                strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                            ps, ps, vir_smt_unsigned_max(arena, w)));
            }
        }
        if (fn->params[pi].mode != MIR_MODE_OUT && fn->params[pi].refinement_name) {
            const char *rpred = NULL;
            if (!vir_build_ref_pred(arena, mod, fn->params[pi].refinement_name, &entry_vals[lid],
                                    mode, &rpred, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            strarr_push(&decls, vir_fmt(arena, "(assert %s)", rpred));
            base_assume |= VIR_ASSUME_REFINEMENT;
        }
    }
    for (uint32_t li = 0; li < lc; ++li) {
        if (!fn->locals[li].is_global || entry_vals[li].valid) continue;
        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t al = 0;
        const char *gs = vir_fmt(arena, "g_%u", li);
        if (vir_array_info(fn->locals[li].type, &al, &w, &sgn, &ib)) {
            if (al <= VIR_SCALAR_ARR_MAX) {
                VirVal av = { .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib,
                              .is_array = 1, .is_scalar_arr = 1, .array_len = al, .valid = 1 };
                vir_val_alloc_elems(arena, &av, (uint32_t)al);
                for (uint64_t k = 0; k < al; ++k) {
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", gs, (unsigned long long)k);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                av.elems[k], vir_sort_str(arena, mode, w, ib)));
                }
                entry_vals[li] = av;
            } else {
                entry_vals[li] = (VirVal){ .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib,
                                           .is_array = 1, .array_len = al, .valid = 1 };
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", gs, vir_arr_sort_str(arena, w, ib)));
            }
        } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf)) {
            entry_vals[li] = (VirVal){ .sym = gs, .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1 };
            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", gs, vir_sort_str(arena, mode, w, ib)));
            if (mode == VIR_ARITH_MATH_INT && !ib) {
                if (sgn)
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                vir_smt_signed_min(arena, w), gs, gs, vir_smt_signed_max(arena, w)));
                else
                    strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                gs, gs, vir_smt_unsigned_max(arena, w)));
            }
        }
    }

    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *rv = NULL; DxSubst *rs = NULL; uint32_t rvc = 0, rsc = 0;
        build_env_subst(arena, fn, entry_vals, 0, NULL, 0, NULL, mode, &rv, &rvc, &rs, &rsc);
        DxNode *req = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->req_ast)
                          ? fn->req_ast : NULL;
        int esc = 0;
        if (!req && !dx_parse_and_check(arena, mod, fn->requires_expr, rv, rvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &req, NULL, &esc, err_buf, err_cap)) {
            free(decls.items); free(obs.items);
            return 0;
        }
        if (mode != VIR_ARITH_MATH_INT && !dx_expr_math_width_ok(req, 512u)) {
            snprintf(err_buf, err_cap, "vir: @requires exceeds 512-bit exact math width in '%s'", fn->name);
            free(decls.items); free(obs.items); return 0;
        }
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0;
        dx_collect_definedness(arena, req, "v_", rs, rsc, "true", &rdefs, &rdcnt);
        for (uint32_t di = 0; di < rdcnt; ++di) {
            VirObKind dk = !strcmp(rdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                         : (!strcmp(rdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, 0, 1000u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   fn->line, fn->col, dk, vir_fmt(arena, "req_def=%u", di),
                   rdefs[di].guard_smt, entry_vals, entry_vals, rdefs[di].smt_pred, VIR_ASSUME_NONE);
            obs.items[obs.count - 1].is_req_def = 1;
        }
        strarr_push(&decls, vir_fmt(arena, "(assert %s)", vir_dx_to_str(arena, req, rs, rsc)));
    }
    uint32_t req_decl_count = decls.count;

    /* Entry snapshot of recursive @decreases measure (single or lexicographic tuple). */
    const char *fn_entry_dec = NULL;
    const char *const *fn_entry_dec_parts = NULL;
    uint32_t fn_entry_dec_count = 0;
    if (fn->decreases_expr && fn->decreases_expr[0]) {
        DxVar *dv = NULL; DxSubst *ds = NULL; uint32_t dvc = 0, dsc = 0;
        build_env_subst(arena, fn, entry_vals, 0, NULL, 0, NULL, mode, &dv, &dvc, &ds, &dsc);
        const char **dparts = NULL;
        uint32_t dcnt = 0;
        if (!vir_split_top_level_commas(arena, fn->decreases_expr, &dparts, &dcnt)) {
            free(decls.items); free(obs.items);
            snprintf(err_buf, err_cap, "vir: malformed @decreases in '%s'", fn->name);
            return 0;
        }
        const char **ep = arena_alloc(arena, sizeof(*ep) * dcnt);
        uint32_t def_idx = 0;
        for (uint32_t mi = 0; mi < dcnt; ++mi) {
            DxNode *dn = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, dparts[mi], dv, dvc,
                                    mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                free(decls.items); free(obs.items);
                return 0;
            }
            if (mode != VIR_ARITH_MATH_INT && !dx_measure_fits_66(dn)) {
                snprintf(err_buf, err_cap, "vir: @decreases measure exceeds 66-bit BV width in '%s' (use --vir-math-int)", fn->name);
                free(decls.items); free(obs.items); return 0;
            }
            DxDefinedOb *ddefs = NULL; uint32_t ddcnt = 0;
            dx_collect_definedness(arena, dn, "v_", ds, dsc, "true", &ddefs, &ddcnt);
            for (uint32_t di = 0; di < ddcnt; ++di, ++def_idx) {
                VirObKind dk = !strcmp(ddefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ddefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, 0, 900u + def_idx, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       fn->line, fn->col, dk, vir_fmt(arena, "dec_def=%u", def_idx),
                       ddefs[di].guard_smt, entry_vals, entry_vals, ddefs[di].smt_pred, base_assume);
            }
            ep[mi] = vir_dx_to_measure_str(arena, mode, dn, ds, dsc);
        }
        fn_entry_dec_parts = ep;
        fn_entry_dec_count = dcnt;
        fn_entry_dec = ep[0];
    }
    if (!depth_acyclic && fn->assurance.max_depth > 0 && fn_entry_dec) {
        unsigned long long kb = fn->assurance.max_depth;
        const char *pred = (mode == VIR_ARITH_MATH_INT)
            ? vir_fmt(arena, "(and (<= 0 %s) (< %s %llu))", fn_entry_dec, fn_entry_dec, kb)
            : vir_fmt(arena, "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))", fn_entry_dec, fn_entry_dec, kb);
        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, 0, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
               fn->line, fn->col, VIR_OB_DEPTH,
               vir_fmt(arena, "max_depth=%llu,measure=%s", kb, fn->decreases_expr),
               "true", entry_vals, entry_vals, pred, base_assume);
    }

    VirEdge **in_edges = arena_alloc(arena, sizeof(*in_edges) * nb);
    uint32_t *in_cnt = arena_alloc(arena, sizeof(*in_cnt) * nb);
    uint32_t *in_cap = arena_alloc(arena, sizeof(*in_cap) * nb);
    memset(in_edges, 0, sizeof(*in_edges) * nb);
    memset(in_cnt, 0, sizeof(*in_cnt) * nb);
    memset(in_cap, 0, sizeof(*in_cap) * nb);

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *vals = lc ? arena_alloc(arena, sizeof(*vals) * lc) : NULL;
        if (lc) memset(vals, 0, sizeof(*vals) * lc);
        const char *pc = "true";
        uint32_t pc_assume = base_assume;

        if (bi == 0) {
            if (lc) memcpy(vals, entry_vals, sizeof(*vals) * lc);
        } else if (in_cnt[bi] == 0) {
            continue;
        } else if (in_cnt[bi] == 1) {
            pc = in_edges[bi][0].pc;
            pc_assume = in_edges[bi][0].assume;
            if (lc) memcpy(vals, in_edges[bi][0].vals, sizeof(*vals) * lc);
        } else {
            uint32_t ec = in_cnt[bi];
            pc_assume = base_assume;
            for (uint32_t e = 0; e < ec; ++e) pc_assume |= in_edges[bi][e].assume;
            const char *pnm = vir_fmt(arena, "_pc_b%u", bi);
            char *pb = NULL; size_t psz = 0;
            FILE *pf = open_memstream(&pb, &psz);
            fprintf(pf, "(define-fun %s () Bool (or", pnm);
            for (uint32_t e = 0; e < ec; ++e) fprintf(pf, " %s", in_edges[bi][e].pc);
            fputs("))", pf);
            fclose(pf);
            strarr_push(&decls, arena_strdup(arena, pb));
            free(pb);
            pc = pnm;

            for (uint32_t li = 0; li < lc; ++li) {
                int all_ok = 1, same = 1;
                VirVal first = in_edges[bi][0].vals[li];
                for (uint32_t e = 0; e < ec; ++e) {
                    VirVal ev = in_edges[bi][e].vals[li];
                    if (!ev.valid || ev.width != first.width ||
                        ev.is_signed != first.is_signed || ev.is_bool != first.is_bool ||
                        ev.is_array != first.is_array || ev.array_len != first.array_len ||
                        ev.is_slice != first.is_slice || ev.is_stride != first.is_stride || ev.is_vec != first.is_vec ||
                        ev.is_result != first.is_result || ev.is_option != first.is_option ||
                        ev.is_enum != first.is_enum || ev.en != first.en) {
                        all_ok = 0; break;
                    }
                    if (strcmp(ev.sym, first.sym) != 0) same = 0;
                    if (first.is_slice && (!ev.slice_len || !first.slice_len || strcmp(ev.slice_len, first.slice_len) != 0 ||
                                           !ev.slice_base || !first.slice_base || strcmp(ev.slice_base, first.slice_base) != 0))
                        same = 0;
                    if (first.is_stride && (!ev.stride_step || !first.stride_step || strcmp(ev.stride_step, first.stride_step) != 0))
                        same = 0;
                    if (first.is_vec && (!ev.vec_cap || !first.vec_cap || strcmp(ev.vec_cap, first.vec_cap) != 0))
                        same = 0;
                    if ((first.is_result || first.is_option) &&
                        ((ev.res_ok == NULL) != (first.res_ok == NULL) ||
                         (ev.res_ok && first.res_ok && strcmp(ev.res_ok, first.res_ok) != 0) ||
                         (ev.res_err == NULL) != (first.res_err == NULL) ||
                         (ev.res_err && first.res_err && strcmp(ev.res_err, first.res_err) != 0)))
                        same = 0;
                    if (first.is_enum && ev.elem_count != first.elem_count) same = 0;
                    if (first.is_enum && same) {
                        for (uint32_t k = 0; k < first.elem_count; ++k) {
                            const char *a = vir_val_get_elem(&ev, k), *b = vir_val_get_elem(&first, k);
                            if ((a == NULL) != (b == NULL) || (a && b && strcmp(a, b) != 0)) { same = 0; break; }
                        }
                    }
                }
                if (!all_ok) continue;
                if (same) {
                    vals[li] = vir_val_clone_elems_copy(arena, &first);
                } else if (first.is_scalar_arr || first.is_struct) {
                    VirVal mv = first;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    uint64_t fcnt = first.is_struct ? (uint64_t)vir_struct_leaf_count(mod, first.st, 0) : first.array_len;
                    vir_val_alloc_elems(arena, &mv, (uint32_t)fcnt);
                    for (uint64_t k = 0; k < fcnt; ++k) {
                        const char *fk = vir_val_get_elem(&first, (uint32_t)k);
                        int esame = 1;
                        for (uint32_t e = 1; e < ec; ++e) {
                            const char *ek = vir_val_get_elem(&in_edges[bi][e].vals[li], (uint32_t)k);
                            if (!ek || !fk || strcmp(ek, fk) != 0) { esame = 0; break; }
                        }
                        if (esame) { mv.elems[k] = fk; continue; }
                        int all_set = (fk != NULL);
                        for (uint32_t e = 1; e < ec && all_set; ++e)
                            if (!vir_val_get_elem(&in_edges[bi][e].vals[li], (uint32_t)k)) all_set = 0;
                        if (!all_set) { mv.elems[k] = NULL; continue; }
                        uint32_t fw = first.width; int fib = first.is_bool;
                        int fl_is_arr = 0;
                        if (first.is_struct) {
                            const MirType *lft = NULL;
                            if (vir_struct_leaf_type(mod, first.st, (uint32_t)k, &lft, 0)) {
                                if (vir_array_info(lft, NULL, &fw, NULL, &fib) ||
                                    vir_slice_info(lft, &fw, NULL, &fib) ||
                                    vir_stride_info(lft, &fw, NULL, &fib) ||
                                    vir_vec_info(lft, &fw, NULL, &fib)) fl_is_arr = 1;
                                else vir_scalar_info_ex(lft, &fw, NULL, &fib, NULL);
                            }
                        }
                        const char *en = vir_fmt(arena, "_ae%u", aseq++);
                        char *mb = NULL; size_t msz = 0;
                        FILE *mf = open_memstream(&mb, &msz);
                        fprintf(mf, "(define-fun %s () %s ", en,
                                fl_is_arr ? vir_arr_sort_str(arena, fw, fib)
                                          : vir_sort_str(arena, mode, fw, fib));
                        for (uint32_t e = 0; e + 1 < ec; ++e)
                            fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, vir_val_get_elem(&in_edges[bi][e].vals[li], (uint32_t)k));
                        fputs(vir_val_get_elem(&in_edges[bi][ec - 1].vals[li], (uint32_t)k), mf);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                        fputc(')', mf);
                        fclose(mf);
                        strarr_push(&decls, arena_strdup(arena, mb));
                        free(mb);
                        mv.elems[k] = en;
                    }
                    vals[li] = mv;
                } else if (first.is_enum) {
                    VirVal mv = first;
                    const char *tname = vir_fmt(arena, "_s%u", seq++);
                    char *tb = NULL; size_t tsz = 0;
                    FILE *tf = open_memstream(&tb, &tsz);
                    fprintf(tf, "(define-fun %s () %s ", tname, vir_sort_str(arena, mode, 64, 0));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(tf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, tf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', tf);
                    fputc(')', tf);
                    fclose(tf);
                    strarr_push(&decls, arena_strdup(arena, tb));
                    free(tb);
                    mv.sym = tname;
                    mv.elems = NULL; mv.elem_count = 0;
                    vals[li] = mv;
                } else if (first.is_result || first.is_option) {
                    VirVal mv = first;
                    const char *tname = vir_fmt(arena, "_s%u", seq++);
                    char *tb = NULL; size_t tsz = 0;
                    FILE *tf = open_memstream(&tb, &tsz);
                    fprintf(tf, "(define-fun %s () %s ", tname, vir_sort_str(arena, mode, 64, 0));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(tf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, tf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', tf);
                    fputc(')', tf);
                    fclose(tf);
                    strarr_push(&decls, arena_strdup(arena, tb));
                    free(tb);
                    mv.sym = tname;
                    const MirType *rty = (li < lc) ? fn->locals[li].type : NULL;
                    uint32_t ow = 0, ew = 0; int osgn = 0, ob = 0, esgn = 0, eb = 0;
                    int has_oty = (rty && (rty->kind == MIR_TY_RESULT || rty->kind == MIR_TY_OPTION) &&
                                   vir_scalar_info_ex(rty->inner, &ow, &osgn, &ob, NULL));
                    int has_ety = (rty && rty->kind == MIR_TY_RESULT && vir_scalar_info_ex(rty->error, &ew, &esgn, &eb, NULL));
                    int any_ok = 0, any_err = 0;
                    for (uint32_t e = 0; e < ec; ++e) {
                        if (in_edges[bi][e].vals[li].res_ok) any_ok = 1;
                        if (in_edges[bi][e].vals[li].res_err) any_err = 1;
                    }
                    if (any_ok && has_oty) {
                        const char *def_ok = ob ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", ow));
                        const char *on = vir_fmt(arena, "_ae%u", aseq++);
                        char *obuf = NULL; size_t osz = 0;
                        FILE *of = open_memstream(&obuf, &osz);
                        fprintf(of, "(define-fun %s () %s ", on, vir_sort_str(arena, mode, ow, ob));
                        for (uint32_t e = 0; e + 1 < ec; ++e) {
                            const char *ak = in_edges[bi][e].vals[li].res_ok;
                            fprintf(of, "(ite %s %s ", in_edges[bi][e].pc, ak ? ak : def_ok);
                        }
                        const char *lk = in_edges[bi][ec - 1].vals[li].res_ok;
                        fputs(lk ? lk : def_ok, of);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', of);
                        fputc(')', of);
                        fclose(of);
                        strarr_push(&decls, arena_strdup(arena, obuf));
                        free(obuf);
                        mv.res_ok = on; mv.ok_w = ow; mv.ok_sgn = osgn; mv.ok_bool = ob;
                    } else mv.res_ok = NULL;
                    if (any_err && has_ety) {
                        const char *def_er = eb ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", ew));
                        const char *en = vir_fmt(arena, "_ae%u", aseq++);
                        char *ebuf = NULL; size_t esz = 0;
                        FILE *ef = open_memstream(&ebuf, &esz);
                        fprintf(ef, "(define-fun %s () %s ", en, vir_sort_str(arena, mode, ew, eb));
                        for (uint32_t e = 0; e + 1 < ec; ++e) {
                            const char *ak = in_edges[bi][e].vals[li].res_err;
                            fprintf(ef, "(ite %s %s ", in_edges[bi][e].pc, ak ? ak : def_er);
                        }
                        const char *lk = in_edges[bi][ec - 1].vals[li].res_err;
                        fputs(lk ? lk : def_er, ef);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', ef);
                        fputc(')', ef);
                        fclose(ef);
                        strarr_push(&decls, arena_strdup(arena, ebuf));
                        free(ebuf);
                        mv.res_err = en; mv.err_w = ew; mv.err_sgn = esgn; mv.err_bool = eb;
                    } else mv.res_err = NULL;
                    {
                        const VirVal *uniq_ok = NULL, *uniq_err = NULL;
                        int ok_cnt = 0, err_cnt = 0;
                        for (uint32_t e = 0; e < ec; ++e) {
                            const VirVal *ev = &in_edges[bi][e].vals[li];
                            if (strcmp(ev->sym, "(_ bv0 64)") != 0 && strcmp(ev->sym, "0") != 0) {
                                ok_cnt++;
                                uniq_ok = ev->ok_val;
                            }
                            if (strcmp(ev->sym, "(_ bv1 64)") != 0 && strcmp(ev->sym, "1") != 0) {
                                err_cnt++;
                                uniq_err = ev->err_val;
                            }
                        }
                        mv.ok_val = (ok_cnt == 1) ? uniq_ok : NULL;
                        mv.err_val = (err_cnt == 1) ? uniq_err : NULL;
                    }
                    vals[li] = mv;
                } else if (first.is_slice) {
                    VirVal mv = first;
                    const char *mn = vir_fmt(arena, "_s%u", seq++);
                    const char *ml = vir_fmt(arena, "_ae%u", aseq++);
                    const char *mb = vir_fmt(arena, "_ae%u", aseq++);
                    char *buf = NULL; size_t sz = 0; FILE *mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () %s ", mn, vir_arr_sort_str(arena, first.width, first.is_bool));
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () (_ BitVec 64) ", ml);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].slice_len);
                    fputs(in_edges[bi][ec - 1].vals[li].slice_len, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                    fprintf(mf, "(define-fun %s () (_ BitVec 64) ", mb);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].slice_base);
                    fputs(in_edges[bi][ec - 1].vals[li].slice_base, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                    mv.sym = mn; mv.slice_len = ml; mv.slice_base = mb;
                    uint32_t ssrc = first.slice_src_local;
                    for (uint32_t e = 1; e < ec; ++e)
                        if (in_edges[bi][e].vals[li].slice_src_local != ssrc) { ssrc = MIR_NO_LOCAL; break; }
                    mv.slice_src_local = ssrc;
                    mv.is_full_sub = 0;
                    mv.sub_lo = NULL;
                    if (first.is_stride) {
                        const char *mst = vir_fmt(arena, "_ae%u", aseq++);
                        buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                        fprintf(mf, "(define-fun %s () (_ BitVec 64) ", mst);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].stride_step);
                        fputs(in_edges[bi][ec - 1].vals[li].stride_step, mf);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                        fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                        mv.stride_step = mst;
                    }
                    if (first.is_vec) {
                        const char *mc = vir_fmt(arena, "_ae%u", aseq++);
                        buf = NULL; sz = 0; mf = open_memstream(&buf, &sz);
                        fprintf(mf, "(define-fun %s () (_ BitVec 64) ", mc);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].vec_cap);
                        fputs(in_edges[bi][ec - 1].vals[li].vec_cap, mf);
                        for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                        fputc(')', mf); fclose(mf); strarr_push(&decls, arena_strdup(arena, buf)); free(buf);
                        mv.vec_cap = mc;
                    }
                    vals[li] = mv;
                } else {
                    const char *mn = vir_fmt(arena, "_s%u", seq++);
                    char *mb = NULL; size_t msz = 0;
                    FILE *mf = open_memstream(&mb, &msz);
                    fprintf(mf, "(define-fun %s () %s ", mn,
                            first.is_array ? vir_arr_sort_str(arena, first.width, first.is_bool)
                                           : vir_sort_str(arena, mode, first.width, first.is_bool));
                    for (uint32_t e = 0; e + 1 < ec; ++e)
                        fprintf(mf, "(ite %s %s ", in_edges[bi][e].pc, in_edges[bi][e].vals[li].sym);
                    fputs(in_edges[bi][ec - 1].vals[li].sym, mf);
                    for (uint32_t e = 0; e + 1 < ec; ++e) fputc(')', mf);
                    fputc(')', mf);
                    fclose(mf);
                    strarr_push(&decls, arena_strdup(arena, mb));
                    free(mb);
                    vals[li] = (VirVal){ .sym = mn, .width = first.width, .is_signed = first.is_signed,
                                         .is_bool = first.is_bool, .is_array = first.is_array,
                                         .array_len = first.array_len, .valid = 1 };
                }
            }
        }

        /* Loop header entry: verify @invariant holds initially, havoc mod_locals,
         * assume @invariant, and snapshot header @decreases measure. */
        int hdr_li = find_loop_by_header(loops, lcnt, bi);
        if (hdr_li >= 0) {
            VirLoop *lp = &loops[hdr_li];
            DxVar *iv = NULL; DxSubst *is = NULL; uint32_t ivc = 0, isc = 0;
            build_env_subst_loop(arena, fn, vals, lp, mode, &iv, &ivc, &is, &isc);
            DxNode *inv_n = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, iv, ivc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &inv_n, NULL, &esc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
            dx_collect_definedness(arena, inv_n, "v_", is, isc, "true", &ldefs, &ldcnt);
            for (uint32_t di = 0; di < ldcnt; ++di) {
                VirObKind dk = !strcmp(ldefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ldefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                      ? pc : vir_fmt(arena, "(and %s %s)", pc, ldefs[di].guard_smt);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, 500u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       blk->term.line, blk->term.col, dk, vir_fmt(arena, "inv_def=%u", di),
                       gpc, entry_vals, vals, ldefs[di].smt_pred, pc_assume);
            }
            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   blk->term.line, blk->term.col, VIR_OB_INV_INIT, lp->inv_expr, pc,
                   entry_vals, vals, vir_dx_to_str(arena, inv_n, is, isc), pc_assume);

            /* Havoc loop-modified locals while preserving untouched frame locals! */
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                const MirType *ltype = fn->locals[li].type;
                uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t alen = 0;
                const MirStruct *st = NULL;
                const MirEnum *en = NULL;
                int is_arr = vir_array_info(ltype, &alen, &w, &sgn, &ib);
                int is_sl = (!is_arr && (vir_slice_info(ltype, &w, &sgn, &ib) ||
                                         vir_stride_info(ltype, &w, &sgn, &ib) ||
                                         vir_vec_info(ltype, &w, &sgn, &ib)));
                int is_st = (!is_arr && !is_sl && vir_struct_info(mod, ltype, &st));
                int is_en = (!is_arr && !is_sl && !is_st && vir_enum_info(mod, ltype, &en));
                int is_res = (!is_arr && !is_sl && !is_st && !is_en && ltype && ltype->kind == MIR_TY_RESULT);
                int is_opt = (!is_arr && !is_sl && !is_st && !is_en && ltype && ltype->kind == MIR_TY_OPTION);
                const char *hv = vir_fmt(arena, "_lhv%u", seq++);
                if (is_arr && alen <= VIR_SCALAR_ARR_MAX) {
                    VirVal av = { .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib,
                                  .is_array = 1, .is_scalar_arr = 1, .array_len = alen, .valid = 1 };
                    vir_val_alloc_elems(arena, &av, (uint32_t)alen);
                    for (uint64_t k = 0; k < alen; ++k) {
                        av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    av.elems[k], vir_sort_str(arena, mode, w, ib)));
                    }
                    vals[li] = av;
                    continue;
                }
                if (is_sl) {
                    int is_v = (ltype->kind == MIR_TY_VEC);
                    int is_stv = (ltype->kind == MIR_TY_STRIDE);
                    int meta_mod = (!lp->mod_meta_locals || lp->mod_meta_locals[li] || !vals[li].valid || !vals[li].is_slice);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_arr_sort_str(arena, w, ib)));
                    if (!meta_mod) {
                        /* Only element contents changed: preserve slice len/base/cap/stride_step! */
                        vals[li].sym = hv;
                        continue;
                    }
                    const char *lsym = vir_fmt(arena, "%s__len", hv);
                    const char *csym = is_v ? vir_fmt(arena, "%s__cap", hv) : NULL;
                    const char *stps = is_stv ? vir_fmt(arena, "%s__step", hv) : NULL;
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", lsym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", lsym));
                    if (is_v) {
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", csym));
                        strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", csym, lsym));
                    }
                    if (is_stv) {
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", stps));
                        strarr_push(&decls, vir_fmt(arena, "(assert (distinct %s (_ bv0 64)))", stps));
                    }
                    vals[li] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib,
                                         .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                         .slice_len = lsym, .slice_base = "(_ bv0 64)",
                                         .stride_step = stps, .vec_cap = csym,
                                         .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                    continue;
                }
                if (is_st) {
                    uint32_t nl = vir_struct_leaf_count(mod, st, 0), cur = 0;
                    VirVal sv = { .sym = hv, .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, nl);
                    vir_struct_init_leaf_syms(arena, mod, st, hv, &sv, &cur, mode, &decls, 1);
                    vals[li] = sv;
                    if (vir_struct_has_inv(st)) {
                        const char *ipred = NULL;
                        if (!vir_build_struct_inv_pred(arena, mod, st, &sv, mode, &ipred, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        if (ipred) {
                            strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                            pc_assume |= VIR_ASSUME_STRUCT_INV;
                        }
                    }
                    continue;
                }
                if (is_en) {
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, 64, 0)));
                    vals[li] = (VirVal){ .sym = hv, .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
                    continue;
                }
                if (is_res || is_opt) {
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, 64, 0)));
                    strarr_push(&decls, vir_fmt(arena, "(assert (or (= %s %s) (= %s %s)))",
                                                hv, mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)",
                                                hv, mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)"));
                    VirVal rv = { .sym = hv, .width = 64, .is_signed = 1,
                                  .is_result = is_res, .is_option = is_opt, .valid = 1 };
                    uint32_t ow = 0, ew = 0; int os = 0, ob = 0, es = 0, eb = 0;
                    if (ltype->inner && vir_scalar_info_ex(ltype->inner, &ow, &os, &ob, NULL)) {
                        const char *ok_s = vir_fmt(arena, "%s__ok", hv);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ok_s, vir_sort_str(arena, mode, ow, ob)));
                        rv.res_ok = ok_s; rv.ok_w = ow; rv.ok_sgn = os; rv.ok_bool = ob;
                    }
                    if (is_res && ltype->error && vir_scalar_info_ex(ltype->error, &ew, &es, &eb, NULL)) {
                        const char *er_s = vir_fmt(arena, "%s__err", hv);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", er_s, vir_sort_str(arena, mode, ew, eb)));
                        rv.res_err = er_s; rv.err_w = ew; rv.err_sgn = es; rv.err_bool = eb;
                    }
                    vals[li] = rv;
                    continue;
                }
                if (!is_arr && !vir_scalar_info_ex(ltype, &w, &sgn, &ib, &isf)) {
                    memset(&vals[li], 0, sizeof(vals[li]));
                    continue;
                }
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv,
                                            is_arr ? vir_arr_sort_str(arena, w, ib)
                                                   : vir_sort_str(arena, mode, w, ib)));
                if (mode == VIR_ARITH_MATH_INT && !ib && !is_arr) {
                    if (sgn) {
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= %s %s) (<= %s %s)))",
                                                    vir_smt_signed_min(arena, w), hv, hv, vir_smt_signed_max(arena, w)));
                    } else {
                        strarr_push(&decls, vir_fmt(arena, "(assert (and (<= 0 %s) (<= %s %s)))",
                                                    hv, hv, vir_smt_unsigned_max(arena, w)));
                    }
                }
                vals[li] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf,
                                     .is_array = is_arr, .array_len = alen, .valid = 1 };
            }

            DxVar *hv_v = NULL; DxSubst *hv_s = NULL; uint32_t hvc = 0, hsc = 0;
            build_env_subst_loop(arena, fn, vals, lp, mode, &hv_v, &hvc, &hv_s, &hsc);
            DxNode *inv_h = NULL;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, hv_v, hvc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &inv_h, NULL, &esc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            const char *hpc = vir_fmt(arena, "_linv%u", seq++);
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s %s))",
                                        hpc, pc, vir_dx_to_str(arena, inv_h, hv_s, hsc)));
            pc = hpc;
            pc_assume |= VIR_ASSUME_LOOP_INV;

            if (lp->dec_expr && lp->dec_expr[0]) {
                const char **lparts = NULL;
                uint32_t ldc = 0;
                if (!vir_split_top_level_commas(arena, lp->dec_expr, &lparts, &ldc)) {
                    free(decls.items); free(obs.items);
                    snprintf(err_buf, err_cap, "vir: malformed loop @decreases in '%s'", fn->name);
                    return 0;
                }
                const char **ep = arena_alloc(arena, sizeof(*ep) * ldc);
                DxNode **dns = arena_alloc(arena, sizeof(*dns) * ldc);
                uint32_t def_idx = 0, mw = 66u;
                for (uint32_t mi = 0; mi < ldc; ++mi) {
                    DxNode *dn = NULL;
                    if (!dx_parse_and_check(arena, mod, lparts[mi], hv_v, hvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (mode != VIR_ARITH_MATH_INT && !dx_measure_fits_66(dn)) {
                        if (dx_measure_fits_130(dn)) mw = 130u;
                        else {
                            snprintf(err_buf, err_cap, "vir: loop @decreases measure exceeds 130-bit BV width in '%s' (use --vir-math-int)", fn->name);
                            free(decls.items); free(obs.items); return 0;
                        }
                    }
                    dns[mi] = dn;
                    DxDefinedOb *ldd = NULL; uint32_t lddc = 0;
                    dx_collect_definedness(arena, dn, "v_", hv_s, hsc, "true", &ldd, &lddc);
                    for (uint32_t di = 0; di < lddc; ++di, ++def_idx) {
                        VirObKind dk = !strcmp(ldd[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                     : (!strcmp(ldd[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                        const char *gpc = (!strcmp(ldd[di].guard_smt, "true"))
                                              ? pc : vir_fmt(arena, "(and %s %s)", pc, ldd[di].guard_smt);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, 600u + def_idx, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                               blk->term.line, blk->term.col, dk, vir_fmt(arena, "ldec_def=%u", def_idx),
                               gpc, entry_vals, vals, ldd[di].smt_pred, pc_assume);
                    }
                }
                for (uint32_t mi = 0; mi < ldc; ++mi)
                    ep[mi] = vir_dx_to_measure_str_w(arena, mode, mw, dns[mi], hv_s, hsc);
                lp->dec_w = mw;
                lp->entry_dec_parts = ep;
                lp->entry_dec_count = ldc;
                lp->entry_dec_smt = ep[0];
                lp->dec_checked = 1;
            } else if (fn->assurance.is_total) {
                free(decls.items); free(obs.items);
                snprintf(err_buf, err_cap, "vir: total loop at bb%u in '%s' requires @decreases(...)", bi, fn->name);
                return 0;
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            if (!is_ghost_proof && !check_no_ghost_leak(fn, in, lc, err_buf, err_cap)) {
                free(decls.items); free(obs.items); return 0;
            }
            if (in->op == MIR_OP_FINISH_STRUCT) {
                uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : in->dst_local;
                if (sl < lc && vals[sl].is_struct && vir_struct_has_inv(vals[sl].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[sl].st, &vals[sl], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, vals[sl].st->name, pc,
                               entry_vals, vals, ipred, pc_assume);
                }
                continue;
            }
            int is_fld_load = ((in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                               in->has_src_path && in->src_path.proj_count >= 1);
            if (is_fld_load) {
                for (uint32_t pk = 0; pk < in->src_path.proj_count; ++pk)
                    if (in->src_path.projs[pk].kind != MIR_PROJ_FIELD) { is_fld_load = 0; break; }
            }
            int is_fld_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                in->has_dst_path && in->dst_path.proj_count >= 1);
            if (is_fld_store) {
                for (uint32_t pk = 0; pk < in->dst_path.proj_count; ++pk)
                    if (in->dst_path.projs[pk].kind != MIR_PROJ_FIELD) { is_fld_store = 0; break; }
            }
            int is_idx_load = (in->op == MIR_OP_LOAD && in->has_src_path &&
                               in->src_path.proj_count == 1 &&
                               in->src_path.projs[0].kind == MIR_PROJ_INDEX);
            int is_idx_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                in->has_dst_path && in->dst_path.proj_count == 1 &&
                                in->dst_path.projs[0].kind == MIR_PROJ_INDEX);
            int is_fld_idx_load = (in->op == MIR_OP_LOAD && in->has_src_path &&
                                   in->src_path.proj_count >= 2 &&
                                   in->src_path.projs[in->src_path.proj_count - 1].kind == MIR_PROJ_INDEX);
            if (is_fld_idx_load) {
                for (uint32_t pk = 0; pk + 1 < in->src_path.proj_count; ++pk)
                    if (in->src_path.projs[pk].kind != MIR_PROJ_FIELD) { is_fld_idx_load = 0; break; }
            }
            int is_fld_idx_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                    in->has_dst_path && in->dst_path.proj_count >= 2 &&
                                    in->dst_path.projs[in->dst_path.proj_count - 1].kind == MIR_PROJ_INDEX);
            if (is_fld_idx_store) {
                for (uint32_t pk = 0; pk + 1 < in->dst_path.proj_count; ++pk)
                    if (in->dst_path.projs[pk].kind != MIR_PROJ_FIELD) { is_fld_idx_store = 0; break; }
            }
            int is_deref_load = (in->op == MIR_OP_LOAD && in->has_src_path &&
                                 in->src_path.proj_count == 1 &&
                                 in->src_path.projs[0].kind == MIR_PROJ_DEREF &&
                                 in->src_path.root_local < lc &&
                                 fn->locals[in->src_path.root_local].type &&
                                 fn->locals[in->src_path.root_local].type->kind == MIR_TY_VIEW_REF &&
                                 vir_scalar_info_ex(fn->locals[in->src_path.root_local].type->inner, NULL, NULL, NULL, NULL));
            int is_deref_store = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                  in->has_dst_path && in->dst_path.proj_count == 1 &&
                                  in->dst_path.projs[0].kind == MIR_PROJ_DEREF &&
                                  in->dst_path.root_local < lc &&
                                  mut_loan[in->dst_path.root_local] &&
                                  fn->locals[in->dst_path.root_local].type &&
                                  fn->locals[in->dst_path.root_local].type->kind == MIR_TY_VIEW_REF);
            int is_proj_ok = (in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_LOAN_READ ||
                              in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_FIELD_MOVE ||
                              in->op == MIR_OP_DROP || in->op == MIR_OP_SLICE_LEN);
            if (!is_idx_load && !is_fld_load && !is_fld_idx_load && !is_deref_load && !is_proj_ok && in->has_src_path && in->src_path.proj_count > 0) goto unsupp;
            if (in->has_src2_path && in->src2_path.proj_count > 0) goto unsupp;
            if (!is_idx_store && !is_fld_store && !is_fld_idx_store && !is_deref_store && in->has_dst_path && in->dst_path.proj_count > 0) goto unsupp;
            if (is_deref_load) {
                if (in->dst_local >= lc) goto unsupp;
                const MirType *it = fn->locals[in->src_path.root_local].type->inner;
                uint32_t iw = 0; int isgn = 0, ib = 0, iisf = 0;
                if (!vir_scalar_info_ex(it, &iw, &isgn, &ib, &iisf)) goto unsupp;
                const char *rs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", rs, vir_sort_str(arena, mode, iw, ib)));
                vals[in->dst_local] = (VirVal){ .sym = rs, .width = iw, .is_signed = isgn,
                                                .is_bool = ib, .is_float = iisf, .valid = 1 };
                continue;
            }
            if (is_deref_store) {
                if (!in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid) goto unsupp;
                continue;
            }
            if (is_fld_idx_load) {
                uint32_t sl = in->src_path.root_local, loff = 0, lcnt_f = 0;
                const MirType *fty = NULL;
                uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, ebool = 0;
                const char *idx64 = NULL;
                if (in->dst_local >= lc || sl >= lc || !vals[sl].is_struct || !vals[sl].st ||
                    !vir_struct_proj_leaf_range(mod, vals[sl].st, in->src_path.projs, in->src_path.proj_count - 1,
                                                &loff, &lcnt_f, &fty) || lcnt_f != 1 ||
                    !vir_proj_idx64(arena, &in->src_path.projs[in->src_path.proj_count - 1].index_expr, lc, vals, &idx64))
                    goto unsupp;
                if (vir_slice_info(fty, NULL, NULL, NULL) ||
                    vir_stride_info(fty, NULL, NULL, NULL) ||
                    vir_vec_info(fty, NULL, NULL, NULL)) {
                    const VirVal *slv = vir_val_get_sub_val(&vals[sl], loff);
                    if (!slv || !slv->valid || !slv->is_slice || slv->is_opaque_elem) goto unsupp;
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", slv->sym, slv->slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, slv->slice_len), pc_assume);
                    const char *rs = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (slv->slice_base && strcmp(slv->slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", slv->slice_base, idx64) : idx64;
                    if (slv->is_stride && slv->stride_step)
                        eff = vir_fmt(arena, "(bvadd %s (bvmul %s %s))",
                                      slv->slice_base ? slv->slice_base : "(_ bv0 64)",
                                      idx64, slv->stride_step);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                                rs, vir_sort_str(arena, mode, slv->width, slv->is_bool),
                                                slv->sym, eff));
                    uses_arrays = 1;
                    vals[in->dst_local] = (VirVal){ .sym = rs, .width = slv->width,
                                                    .is_signed = slv->is_signed, .is_bool = slv->is_bool, .valid = 1 };
                    continue;
                }
                if (!vir_array_info(fty, &alen, &ew, &esgn, &ebool) ||
                    !vir_val_get_elem(&vals[sl], loff))
                    goto unsupp;
                const char *asym = vir_val_get_elem(&vals[sl], loff);
                const char *bsig = vir_fmt(arena, "sarr=%s[%llu],idx=%s", asym, (unsigned long long)alen, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)alen), pc_assume);
                const char *rs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                            rs, vir_sort_str(arena, mode, ew, ebool), asym, idx64));
                vals[in->dst_local] = (VirVal){ .sym = rs, .width = ew, .is_signed = esgn, .is_bool = ebool, .valid = 1 };
                continue;
            }
            if (is_fld_idx_store) {
                uint32_t dl = in->dst_path.root_local, loff = 0, lcnt_f = 0;
                const MirType *fty = NULL;
                uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, ebool = 0;
                const char *idx64 = NULL;
                if (dl >= lc || !vals[dl].is_struct || !vals[dl].st ||
                    !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid ||
                    !vir_struct_proj_leaf_range(mod, vals[dl].st, in->dst_path.projs, in->dst_path.proj_count - 1,
                                                &loff, &lcnt_f, &fty) || lcnt_f != 1 ||
                    !vir_proj_idx64(arena, &in->dst_path.projs[in->dst_path.proj_count - 1].index_expr, lc, vals, &idx64))
                    goto unsupp;
                if (vir_slice_info(fty, NULL, NULL, NULL) ||
                    vir_stride_info(fty, NULL, NULL, NULL) ||
                    vir_vec_info(fty, NULL, NULL, NULL)) {
                    const VirVal *slv = vir_val_get_sub_val(&vals[dl], loff);
                    if (!slv || !slv->valid || !slv->is_slice || slv->is_opaque_elem) goto unsupp;
                    VirVal nv = *slv;
                    uint32_t bl = nv.slice_src_local;
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", nv.sym, nv.slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, nv.slice_len), pc_assume);
                    const char *ns = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (nv.slice_base && strcmp(nv.slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", nv.slice_base, idx64) : idx64;
                    if (nv.is_stride && nv.stride_step)
                        eff = vir_fmt(arena, "(bvadd %s (bvmul %s %s))",
                                      nv.slice_base ? nv.slice_base : "(_ bv0 64)",
                                      idx64, nv.stride_step);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                                ns, vir_arr_sort_str(arena, nv.width, nv.is_bool),
                                                nv.sym, eff, vals[in->src_path.root_local].sym));
                    uses_arrays = 1;
                    nv.sym = ns;
                    vir_val_set_sub_val(arena, &vals[dl], loff, &nv);
                    if (bl != MIR_NO_LOCAL && bl < lc) {
                        vir_invalidate_slice_deps(vals, lc, bl, dl);
                        if (vals[bl].valid && vals[bl].is_scalar_arr) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            VirVal bnv = vir_val_clone_elems_copy(arena, &vals[bl]);
                            bnv.sym = bhv;
                            for (uint64_t k = 0; k < bnv.array_len; ++k) {
                                bnv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            bnv.elems[k], vir_sort_str(arena, mode, bnv.width, bnv.is_bool)));
                            }
                            vals[bl] = bnv;
                        } else if (vals[bl].valid && (vals[bl].is_array || vals[bl].is_slice)) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        bhv, vir_arr_sort_str(arena, vals[bl].width, vals[bl].is_bool)));
                            vals[bl].sym = bhv;
                        } else {
                            memset(&vals[bl], 0, sizeof(vals[bl]));
                        }
                    }
                    continue;
                }
                if (!vir_array_info(fty, &alen, &ew, &esgn, &ebool) ||
                    !vir_val_get_elem(&vals[dl], loff))
                    goto unsupp;
                const char *asym = vir_val_get_elem(&vals[dl], loff);
                const char *bsig = vir_fmt(arena, "sarr=%s[%llu],idx=%s", asym, (unsigned long long)alen, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)alen), pc_assume);
                const char *ns = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                            ns, vir_arr_sort_str(arena, ew, ebool),
                                            asym, idx64, vals[in->src_path.root_local].sym));
                vir_val_set_elem(arena, &vals[dl], loff, ns);
                continue;
            }
            if (is_fld_load) {
                uint32_t sl = in->src_path.root_local;
                if (in->dst_local >= lc || sl >= lc) goto unsupp;
                if (!vals[sl].valid) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[sl].type) ||
                        vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        continue;
                    }
                    goto unsupp;
                }
                uint32_t loff = 0, lcnt_f = 0; const MirType *fty = NULL;
                if (!vals[sl].is_struct || !vals[sl].st ||
                    !vir_struct_proj_leaf_range(mod, vals[sl].st, in->src_path.projs, in->src_path.proj_count,
                                                &loff, &lcnt_f, &fty)) goto unsupp;
                if (lcnt_f == 1 && vir_scalar_info_ex(fty, NULL, NULL, NULL, NULL)) {
                    const char *lsym = vir_val_get_elem(&vals[sl], loff);
                    if (!lsym) goto unsupp;
                    uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
                    vir_scalar_info_ex(fty, &fw, &fsgn, &fib, &fisf);
                    vals[in->dst_local] = (VirVal){ .sym = lsym, .width = fw,
                                                    .is_signed = fsgn, .is_bool = fib, .is_float = fisf, .valid = 1 };
                    if (fn->locals[in->dst_local].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                                &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, fw, fsgn,
                               in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                               pc, entry_vals, vals, rpred, pc_assume);
                    }
                } else if (lcnt_f == 1 && vir_array_info(fty, NULL, NULL, NULL, NULL)) {
                    const char *lsym = vir_val_get_elem(&vals[sl], loff);
                    if (!lsym) goto unsupp;
                    uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, eb = 0;
                    vir_array_info(fty, &alen, &ew, &esgn, &eb);
                    vals[in->dst_local] = (VirVal){ .sym = lsym, .width = ew, .is_signed = esgn, .is_bool = eb,
                                                    .is_array = 1, .array_len = alen, .valid = 1 };
                } else if (lcnt_f == 1 && (vir_slice_info(fty, NULL, NULL, NULL) ||
                                           vir_stride_info(fty, NULL, NULL, NULL) ||
                                           vir_vec_info(fty, NULL, NULL, NULL))) {
                    const VirVal *slv = vir_val_get_sub_val(&vals[sl], loff);
                    if (!slv) goto unsupp;
                    vals[in->dst_local] = *slv;
                } else if (fty && fty->kind == MIR_TY_STRUCT) {
                    const MirStruct *sub = mir_find_struct(mod, fty->name);
                    VirVal sv = { .sym = vir_fmt(arena, "_st%u", seq++),
                                  .is_struct = 1, .st = sub, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, lcnt_f);
                    for (uint32_t k = 0; k < lcnt_f; ++k) {
                        const VirVal *sub_v = vir_val_get_sub_val(&vals[sl], loff + k);
                        if (sub_v) vir_val_set_sub_val(arena, &sv, k, sub_v);
                        else sv.elems[k] = vir_val_get_elem(&vals[sl], loff + k);
                    }
                    vals[in->dst_local] = sv;
                } else goto unsupp;
                continue;
            }
            if (is_fld_store) {
                uint32_t dl = in->dst_path.root_local;
                const MirStruct *st = NULL;
                if (dl >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vir_struct_info(mod, fn->locals[dl].type, &st)) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[dl].type)) {
                        memset(&vals[dl], 0, sizeof(vals[dl]));
                        continue;
                    }
                    goto unsupp;
                }
                uint32_t loff = 0, lcnt_f = 0; const MirType *fty = NULL;
                if (!vir_struct_proj_leaf_range(mod, st, in->dst_path.projs, in->dst_path.proj_count,
                                                &loff, &lcnt_f, &fty) ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                if (!vals[dl].is_struct) {
                    vals[dl] = (VirVal){ .sym = vir_fmt(arena, "_st%u", seq++),
                                         .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &vals[dl], vir_struct_leaf_count(mod, st, 0));
                }
                const VirVal *srcv = &vals[in->src_path.root_local];
                if (lcnt_f == 1 && !srcv->is_struct) {
                    if (srcv->is_slice || srcv->is_vec || srcv->is_stride)
                        vir_val_set_sub_val(arena, &vals[dl], loff, srcv);
                    else if (srcv->is_array && srcv->is_scalar_arr)
                        vir_val_set_elem(arena, &vals[dl], loff,
                                         vir_materialize_scalar_arr(arena, srcv, &seq, &aseq, &decls, &uses_arrays));
                    else
                        vir_val_set_elem(arena, &vals[dl], loff, srcv->sym);
                } else if (srcv->is_struct && srcv->elem_count == lcnt_f) {
                    for (uint32_t k = 0; k < lcnt_f; ++k) {
                        const VirVal *sub_v = vir_val_get_sub_val(srcv, k);
                        if (sub_v) vir_val_set_sub_val(arena, &vals[dl], loff + k, sub_v);
                        else vir_val_set_elem(arena, &vals[dl], loff + k, vir_val_get_elem(srcv, k));
                    }
                } else goto unsupp;
                continue;
            }
            if (is_idx_load) {
                uint32_t al = in->src_path.root_local;
                if (in->dst_local >= lc || al >= lc || !vals[al].valid || vals[al].is_opaque_elem ||
                    (!vals[al].is_array && !vals[al].is_slice)) goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                if (vals[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", vals[al].sym, vals[al].slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, vals[al].slice_len), pc_assume);
                    const char *rs = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (vals[al].slice_base && strcmp(vals[al].slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", vals[al].slice_base, idx64) : idx64;
                    if (vals[al].is_stride && vals[al].stride_step)
                        eff = vir_fmt(arena, "(bvadd %s (bvmul %s %s))",
                                      vals[al].slice_base ? vals[al].slice_base : "(_ bv0 64)",
                                      idx64, vals[al].stride_step);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                                rs, vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, eff));
                    vals[in->dst_local] = (VirVal){ .sym = rs, .width = vals[al].width,
                                                    .is_signed = vals[al].is_signed, .is_bool = vals[al].is_bool, .valid = 1 };
                    continue;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           vals[al].sym, (unsigned long long)vals[al].array_len, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)vals[al].array_len),
                       pc_assume);
                const char *rs = NULL;
                if (vals[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->src_path.projs[0].index_expr;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < vals[al].array_len) {
                        rs = vir_val_get_elem(&vals[al], (uint32_t)ix->value);
                    } else {
                        rs = vir_fmt(arena, "_s%u", seq++);
                        char *eb = NULL; size_t esz = 0;
                        FILE *ef = open_memstream(&eb, &esz);
                        fprintf(ef, "(define-fun %s () %s ", rs,
                                vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool));
                        for (uint64_t k = 0; k + 1 < vals[al].array_len; ++k)
                            fprintf(ef, "(ite (= %s (_ bv%llu 64)) %s ",
                                    idx64, (unsigned long long)k, vir_val_get_elem(&vals[al], (uint32_t)k));
                        fputs(vir_val_get_elem(&vals[al], (uint32_t)(vals[al].array_len - 1)), ef);
                        for (uint64_t k = 0; k + 1 < vals[al].array_len; ++k) fputc(')', ef);
                        fputc(')', ef);
                        fclose(ef);
                        strarr_push(&decls, arena_strdup(arena, eb));
                        free(eb);
                    }
                } else {
                    rs = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                                rs, vir_sort_str(arena, mode, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, idx64));
                }
                vals[in->dst_local] = (VirVal){ .sym = rs, .width = vals[al].width,
                                                .is_signed = vals[al].is_signed, .is_bool = vals[al].is_bool, .valid = 1 };
                continue;
            }
            if (is_idx_store) {
                uint32_t al = in->dst_path.root_local;
                if (al >= lc || !vals[al].valid || vals[al].is_opaque_elem || (!vals[al].is_array && !vals[al].is_slice) ||
                    !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                const char *idx64 = NULL;
                if (!vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, vals, &idx64)) goto unsupp;
                if (vals[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", vals[al].sym, vals[al].slice_len, idx64);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                           vir_fmt(arena, "(bvult %s %s)", idx64, vals[al].slice_len), pc_assume);
                    const char *ns = vir_fmt(arena, "_s%u", seq++);
                    const char *eff = (vals[al].slice_base && strcmp(vals[al].slice_base, "(_ bv0 64)") != 0)
                        ? vir_fmt(arena, "(bvadd %s %s)", vals[al].slice_base, idx64) : idx64;
                    if (vals[al].is_stride && vals[al].stride_step)
                        eff = vir_fmt(arena, "(bvadd %s (bvmul %s %s))",
                                      vals[al].slice_base ? vals[al].slice_base : "(_ bv0 64)",
                                      idx64, vals[al].stride_step);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                                ns, vir_arr_sort_str(arena, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, eff, vals[in->src_path.root_local].sym));
                    vals[al].sym = ns;
                    if (vals[al].slice_src_local != MIR_NO_LOCAL && vals[al].slice_src_local < lc) {
                        uint32_t bl = vals[al].slice_src_local;
                        vir_invalidate_slice_deps(vals, lc, bl, al);
                        if (vals[bl].valid && vals[bl].is_scalar_arr) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            VirVal nv = vir_val_clone_elems_copy(arena, &vals[bl]);
                            nv.sym = bhv;
                            for (uint64_t k = 0; k < nv.array_len; ++k) {
                                nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                            }
                            vals[bl] = nv;
                        } else if (vals[bl].valid && (vals[bl].is_array || vals[bl].is_slice)) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        bhv, vir_arr_sort_str(arena, vals[bl].width, vals[bl].is_bool)));
                            vals[bl].sym = bhv;
                        } else {
                            memset(&vals[bl], 0, sizeof(vals[bl]));
                        }
                    }
                    vir_invalidate_slice_deps(vals, lc, al, al);
                    continue;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           vals[al].sym, (unsigned long long)vals[al].array_len, idx64);
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)vals[al].array_len),
                       pc_assume);
                const char *ns = vir_fmt(arena, "_s%u", seq++);
                if (vals[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                    const char *vsym = vals[in->src_path.root_local].sym;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < vals[al].array_len) {
                        vir_val_set_elem(arena, &vals[al], (uint32_t)ix->value, vsym);
                    } else {
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[al]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (ite (= %s (_ bv%llu 64)) %s %s))",
                                                        en, vir_sort_str(arena, mode, nv.width, nv.is_bool),
                                                        idx64, (unsigned long long)k, vsym, vir_val_get_elem(&nv, (uint32_t)k)));
                            nv.elems[k] = en;
                        }
                        vals[al] = nv;
                    }
                    vals[al].sym = ns;
                } else {
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                                ns, vir_arr_sort_str(arena, vals[al].width, vals[al].is_bool),
                                                vals[al].sym, idx64, vals[in->src_path.root_local].sym));
                    vals[al].sym = ns;
                }
                vir_invalidate_slice_deps(vals, lc, al, al);
                continue;
            }

            switch (in->op) {
            case MIR_OP_NOP:
            case MIR_OP_END_SCOPE:
            case MIR_OP_LOOP_INDEX:
                break;

            case MIR_OP_CONST_FLOAT: {
                if (in->dst_local >= lc || mode == VIR_ARITH_MATH_INT) goto unsupp;
                uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf) || !isf) goto unsupp;
                const char *fs = vir_fmt(arena, "_fl%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", fs, w));
                vals[in->dst_local] = (VirVal){ .sym = fs, .width = w, .is_signed = sgn, .is_float = 1, .valid = 1 };
                break;
            }
            case MIR_OP_CONST_INT: {
                if (in->dst_local >= lc) goto unsupp;
                uint32_t w = 0; int sgn = 0, ib = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &sgn, &ib);
                vals[in->dst_local] = (VirVal){
                    .sym = ib ? (in->int_imm ? "true" : "false")
                              : vir_const_str_inst(arena, mode, in, w, sgn),
                    .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                };
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, w, sgn,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;
            }
            case MIR_OP_CONST_BOOL:
                if (in->dst_local >= lc) goto unsupp;
                vals[in->dst_local] = (VirVal){
                    .sym = in->int_imm ? "true" : "false",
                    .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1
                };
                break;

            case MIR_OP_CONST_NULL: {
                const MirStruct *nst = NULL;
                uint64_t nal = 0; uint32_t naw = 0; int nasgn = 0, nab = 0;
                if (in->dst_local >= lc) goto unsupp;
                if (vir_struct_info(mod, fn->locals[in->dst_local].type, &nst)) {
                    uint32_t nl = vir_struct_leaf_count(mod, nst, 0), cur = 0;
                    VirVal sv = { .sym = vir_fmt(arena, "_s%u", seq++), .is_struct = 1, .st = nst, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, nl);
                    uint32_t prev_dc = decls.count;
                    vir_struct_init_leaf_syms(arena, mod, nst, sv.sym, &sv, &cur, mode, &decls, 2);
                    if (decls.count > prev_dc) uses_arrays = 1;
                    vals[in->dst_local] = sv;
                } else if (vir_array_info(fn->locals[in->dst_local].type, &nal, &naw, &nasgn, &nab)) {
                    const char *z = nab ? "false"
                        : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", naw));
                    const char *as = vir_fmt(arena, "_s%u", seq++);
                    if (nal <= VIR_SCALAR_ARR_MAX) {
                        VirVal av = { .sym = as, .width = naw, .is_signed = nasgn, .is_bool = nab,
                                      .is_array = 1, .is_scalar_arr = 1, .array_len = nal, .valid = 1 };
                        vir_val_alloc_elems(arena, &av, (uint32_t)nal);
                        for (uint64_t k = 0; k < nal; ++k) av.elems[k] = z;
                        vals[in->dst_local] = av;
                    } else {
                        /* Quantified zero-init avoids STORE_ALL in cvc5 CPC. */
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", as, vir_arr_sort_str(arena, naw, nab)));
                        strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (bvult _vk (_ bv%llu 64)) (= (select %s _vk) %s))))",
                                                    (unsigned long long)nal, as, z));
                        uses_arrays = 1;
                        vals[in->dst_local] = (VirVal){ .sym = as, .width = naw, .is_signed = nasgn, .is_bool = nab,
                                                        .is_array = 1, .array_len = nal, .valid = 1 };
                    }
                } else if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                } else {
                    uint32_t w = 0; int sgn = 0, ib = 0;
                    if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL)) goto unsupp;
                    vals[in->dst_local] = (VirVal){
                        .sym = ib ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", w)),
                        .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                    };
                }
                break;
            }

            case MIR_OP_COPY:
            case MIR_OP_MOVE:
            case MIR_OP_LOAD:
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vals[in->src_path.root_local].valid) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->src_path.root_local].type) ||
                        vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        break;
                    }
                    goto unsupp;
                }
                vals[in->dst_local] = vir_val_clone_elems_copy(arena, &vals[in->src_path.root_local]);
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &vals[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           vals[in->dst_local].width, vals[in->dst_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;

            case MIR_OP_GLOBAL_STORE:
            case MIR_OP_STORE:
                if (!in->has_dst_path || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                if (!vals[in->src_path.root_local].valid) {
                    if (in->op == MIR_OP_STORE &&
                        (vir_is_opaque_local_ty_mod(mod, fn->locals[in->src_path.root_local].type) ||
                         vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_path.root_local].type))) {
                        memset(&vals[in->dst_path.root_local], 0, sizeof(vals[in->dst_path.root_local]));
                        break;
                    }
                    goto unsupp;
                }
                vals[in->dst_path.root_local] = vir_val_clone_elems_copy(arena, &vals[in->src_path.root_local]);
                {
                    VirVal *dv = &vals[in->dst_path.root_local];
                    uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                    if (dv->valid && !dv->is_bool && !dv->is_float && !dv->is_array &&
                        !dv->is_slice && !dv->is_struct && !dv->is_enum && !dv->is_result && !dv->is_option &&
                        vir_scalar_info_ex(fn->locals[in->dst_path.root_local].type, &dw, &dsgn, &dib, &disf) &&
                        !dib && !disf && (dv->width != dw || dv->is_signed != dsgn)) {
                        if (mode == VIR_ARITH_BV && dv->width != dw) {
                            const char *ce = vir_bv_coerce(arena, dv, dw, 0);
                            if (ce) {
                                const char *cs = vir_fmt(arena, "_s%u", seq++);
                                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec %u) %s)", cs, dw, ce));
                                dv->sym = cs;
                            }
                        }
                        dv->width = dw;
                        dv->is_signed = dsgn;
                    }
                }
                if (fn->locals[in->dst_path.root_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_path.root_local].refinement_name,
                                            &vals[in->dst_path.root_local], mode, &rpred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           vals[in->dst_path.root_local].width, vals[in->dst_path.root_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_path.root_local].refinement_name,
                           pc, entry_vals, vals, rpred, pc_assume);
                }
                break;

            case MIR_OP_SLICE_LEN:
                if (in->dst_local < lc && in->has_src_path && in->src_path.root_local < lc) {
                    VirVal sv = {0};
                    if (in->src_path.proj_count > 0) {
                        if (!vir_resolve_proj_val(arena, mod, &vals[in->src_path.root_local], &in->src_path, &sv))
                            goto unsupp;
                    } else if (vals[in->src_path.root_local].valid) {
                        sv = vals[in->src_path.root_local];
                    } else goto unsupp;
                    if (sv.is_slice && sv.slice_len)
                        vals[in->dst_local] = (VirVal){ .sym = sv.slice_len, .width = 64, .is_signed = 1, .valid = 1 };
                    else if (sv.is_array)
                        vals[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len),
                                                        .width = 64, .is_signed = 1, .valid = 1 };
                    else goto unsupp;
                } else goto unsupp;
                break;

            case MIR_OP_SLICE_SUB: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t src_l = in->src_path.root_local;
                VirVal sv = vals[src_l];
                if (!sv.is_slice && !sv.is_array) goto unsupp;
                const char *arr_s = sv.sym;
                const char *base_len = sv.is_slice ? sv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                const char *base_off = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                if (sv.is_opaque_elem) {
                    unsigned flags = (unsigned)in->int_imm;
                    if (flags & MIR_SLICE_UTF8) goto unsupp;
                    const char *lo = NULL, *nl_raw = NULL, *step_s = NULL, *bpred = NULL;
                    int exact = 1;
                    if (!vir_resolve_slice_sub_bounds_ex(arena, in, vals, lc, base_len, NULL,
                                                         &lo, &nl_raw, &step_s, &bpred, &exact, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (!(flags & MIR_SLICE_OPTION)) {
                        const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, bpred, pc_assume);
                    }
                    const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                    const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvadd %s %s))", nb_s, base_off, lo));
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)", nl_s, nl_raw));
                    VirVal sub_v = { .sym = arr_s, .is_slice = 1, .is_opaque_elem = 1,
                                     .is_stride = (step_s != NULL), .stride_step = step_s,
                                     .slice_len = nl_s, .slice_base = nb_s,
                                     .slice_src_local = src_l, .valid = 1 };
                    if (flags & MIR_SLICE_OPTION) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))", tag, bpred));
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = sub_v;
                        vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1,
                                                        .is_option = 1, .ok_val = pvc, .valid = 1 };
                    } else {
                        vals[in->dst_local] = sub_v;
                    }
                    break;
                }
                if (sv.is_array && sv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    arr_s = vir_fmt(arena, "_s%u", seq++);
                    const char *z = sv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", sv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, sv.width, sv.is_bool)));
                    char *ab = NULL; size_t asz = 0;
                    FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", arr_s, vir_arr_sort_str(arena, sv.width, sv.is_bool));
                    for (uint64_t k = 0; k < sv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < sv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&sv, (uint32_t)k) ? vir_val_get_elem(&sv, (uint32_t)k) : z);
                    fputc(')', af);
                    fclose(af);
                    strarr_push(&decls, arena_strdup(arena, ab));
                    free(ab);
                    uses_arrays = 1;
                }
                unsigned flags = (unsigned)in->int_imm;
                const char *utf8_bytes = (flags & MIR_SLICE_UTF8) && sv.width == 8 && !sv.is_bool ? arr_s : NULL;
                const char *lo = NULL, *nl_raw = NULL, *step_s = NULL, *bpred = NULL;
                int exact = 1;
                if (!vir_resolve_slice_sub_bounds_ex(arena, in, vals, lc, base_len, utf8_bytes,
                                                     &lo, &nl_raw, &step_s, &bpred, &exact, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                if (!(flags & MIR_SLICE_OPTION)) {
                    const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, bpred, pc_assume);
                }
                const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                const char *eff_lo = (sv.is_slice && sv.is_stride && sv.stride_step)
                    ? vir_fmt(arena, "(bvmul %s %s)", lo, sv.stride_step) : lo;
                const char *eff_step = (sv.is_slice && sv.is_stride && sv.stride_step)
                    ? (step_s ? vir_fmt(arena, "(bvmul %s %s)", sv.stride_step, step_s) : sv.stride_step)
                    : step_s;
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvadd %s %s))",
                                            nb_s, base_off, eff_lo));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)", nl_s, nl_raw));
                int is_full = (!eff_step && !strcmp(base_off, "(_ bv0 64)") && !strcmp(lo, "(_ bv0 64)") && !strcmp(nl_raw, base_len));
                uint32_t root_src = (sv.is_slice && sv.slice_src_local != MIR_NO_LOCAL && sv.slice_src_local < lc)
                    ? sv.slice_src_local : src_l;
                VirVal sub_v = { .sym = arr_s, .width = sv.width, .is_signed = sv.is_signed,
                                 .is_bool = sv.is_bool, .is_slice = 1,
                                 .is_stride = (eff_step != NULL), .stride_step = eff_step,
                                 .slice_len = nl_s, .slice_base = nb_s, .slice_src_local = root_src,
                                 .sub_lo = lo, .is_full_sub = is_full, .valid = 1 };
                if (flags & MIR_SLICE_OPTION) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    if (exact) {
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                    tag, bpred));
                    } else {
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", tag));
                        strarr_push(&decls, vir_fmt(arena, "(assert (or (= %s (_ bv0 64)) (= %s (_ bv1 64))))", tag, tag));
                    }
                    VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = sub_v;
                    vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1,
                                                    .is_option = 1, .ok_val = pvc, .valid = 1 };
                } else {
                    vals[in->dst_local] = sub_v;
                }
                const MirType *dty_sub = in->dst_local < lc ? fn->locals[in->dst_local].type : NULL;
                const MirType *vty_sub = ((flags & MIR_SLICE_OPTION) && dty_sub && dty_sub->kind == MIR_TY_OPTION)
                    ? dty_sub->inner : dty_sub;
                int is_mut_sub = ((flags & MIR_SLICE_WRITE_TARGET) != 0) ||
                    (vty_sub && (vty_sub->kind == MIR_TY_VIEW_SLICE || vty_sub->kind == MIR_TY_STRIDE ||
                                 vty_sub->kind == MIR_TY_VIEW_REF) &&
                     vty_sub->access == MIR_ORIGIN_MUT);
                if (is_mut_sub) {
                    if (vals[src_l].valid && vals[src_l].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[src_l]);
                        nv.sym = hv;
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                        }
                        vals[src_l] = nv;
                    } else if (vals[src_l].valid && (vals[src_l].is_array || vals[src_l].is_slice)) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    hv, vir_arr_sort_str(arena, vals[src_l].width, vals[src_l].is_bool)));
                        vals[src_l].sym = hv;
                    }
                    if (root_src != src_l && root_src < lc) {
                        if (vals[root_src].valid && vals[root_src].is_scalar_arr) {
                            const char *hv = vir_fmt(arena, "_s%u", seq++);
                            VirVal nv = vir_val_clone_elems_copy(arena, &vals[root_src]);
                            nv.sym = hv;
                            for (uint64_t k = 0; k < nv.array_len; ++k) {
                                nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                            }
                            vals[root_src] = nv;
                        } else if (vals[root_src].valid && (vals[root_src].is_array || vals[root_src].is_slice)) {
                            const char *hv = vir_fmt(arena, "_s%u", seq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        hv, vir_arr_sort_str(arena, vals[root_src].width, vals[root_src].is_bool)));
                            vals[root_src].sym = hv;
                        }
                    }
                    uses_arrays = 1;
                }
                break;
            }

            case MIR_OP_SLICE_FILL: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = vals[dl];
                if (!dsv.is_slice || dsv.is_opaque_elem) goto unsupp;
                const char *vs = vir_bv_coerce(arena, &vals[in->src_path.root_local], dsv.width, dsv.is_bool);
                if (!vs) goto unsupp;
                const char *f_lo = dsv.slice_base ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dsv.slice_len : vir_fmt(arena, "(bvadd %s %s)", f_lo, dsv.slice_len);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                if (!dsv.is_stride) {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (= (select %s _vk) "
                        "(ite (and (bvule %s _vk) (bvult _vk %s)) %s (select %s _vk))))))",
                        pc, na, f_lo, f_hi, vs, dsv.sym));
                }
                uses_arrays = 1;
                vals[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc &&
                    vals[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (vals[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            if (dsv.is_stride) {
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            en, vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                            } else {
                                const char *ok_e = vir_val_get_elem(&nv, (uint32_t)k) ? vir_val_get_elem(&nv, (uint32_t)k) : vs;
                                strarr_push(&decls, vir_fmt(arena,
                                    "(define-fun %s () %s (ite (and (bvule %s (_ bv%llu 64)) (bvult (_ bv%llu 64) %s)) %s %s))",
                                    en, vir_sort_str(arena, mode, nv.width, nv.is_bool),
                                    f_lo, (unsigned long long)k, (unsigned long long)k, f_hi, vs, ok_e));
                            }
                            nv.elems[k] = en;
                        }
                        vals[bl] = nv;
                    }
                    vals[bl].sym = na;
                    vir_invalidate_slice_deps(vals, lc, bl, dl);
                }
                vir_invalidate_slice_deps(vals, lc, dl, dl);
                break;
            }

            case MIR_OP_SLICE_COPY: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid || !vals[in->src_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local, sl = in->src_path.root_local;
                VirVal dsv = vals[dl], ssv = vals[sl];
                if ((!dsv.is_slice && !dsv.is_array) || (!ssv.is_slice && !ssv.is_array)) goto unsupp;
                if (dsv.is_opaque_elem || ssv.is_opaque_elem) {
                    if (!dsv.is_opaque_elem || !ssv.is_opaque_elem) goto unsupp;
                    const char *dlen = dsv.is_slice ? dsv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)dsv.array_len);
                    const char *slen = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                    const char *eq_len = vir_fmt(arena, "(= %s %s)", dlen, slen);
                    if (!fallible_cp) {
                        const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, eq_len, pc_assume);
                    }
                    const MirType *dty_cp = mir_resolve_path_type(mod, fn, &in->dst_path);
                    if (check_no_abort && dty_cp && dty_cp->inner &&
                        mir_type_has_unverified_destructor(mod, fn, dty_cp->inner)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "destructor_safety", pc, entry_vals, vals, "false", pc_assume);
                    }
                    if (fn->assurance.is_total && dty_cp && dty_cp->inner &&
                        vir_elem_dtor_not_total(mod, dty_cp->inner)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_TERMINATION, "implicit destructor", pc, entry_vals, vals, "false", pc_assume);
                    }
                    if (dty_cp && dty_cp->inner && mir_type_has_impure_destructor(mod, dty_cp->inner)) {
                        vir_havoc_globals(arena, fn, vals, lc, mode, &seq, &aseq, &decls, &uses_arrays);
                    }
                    if (fallible_cp) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                    tag, eq_len));
                        vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                        .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                    }
                    break;
                }
                if (dsv.width != ssv.width || dsv.is_bool != ssv.is_bool) goto unsupp;
                const char *dlen = dsv.is_slice ? dsv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)dsv.array_len);
                const char *slen = ssv.is_slice ? ssv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                const char *sbase = ssv.is_slice && ssv.slice_base ? ssv.slice_base : "(_ bv0 64)";
                const char *src_arr = ssv.sym;
                if (ssv.is_array && ssv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    src_arr = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = ssv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", ssv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, ssv.width, ssv.is_bool)));
                    char *ab = NULL; size_t asz = 0;
                    FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", src_arr, vir_arr_sort_str(arena, ssv.width, ssv.is_bool));
                    for (uint64_t k = 0; k < ssv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < ssv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&ssv, (uint32_t)k) ? vir_val_get_elem(&ssv, (uint32_t)k) : z);
                    fputc(')', af);
                    fclose(af);
                    strarr_push(&decls, arena_strdup(arena, ab));
                    free(ab);
                }
                const char *dst_arr = dsv.sym;
                if (dsv.is_array && dsv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    dst_arr = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = dsv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", dsv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, dsv.width, dsv.is_bool)));
                    char *ab = NULL; size_t asz = 0;
                    FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", dst_arr, vir_arr_sort_str(arena, dsv.width, dsv.is_bool));
                    for (uint64_t k = 0; k < dsv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < dsv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&dsv, (uint32_t)k) ? vir_val_get_elem(&dsv, (uint32_t)k) : z);
                    fputc(')', af);
                    fclose(af);
                    strarr_push(&decls, arena_strdup(arena, ab));
                    free(ab);
                }
                int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                const char *eq_len = vir_fmt(arena, "(= %s %s)", dlen, slen);
                if (!fallible_cp) {
                    const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, eq_len, pc_assume);
                }
                const char *f_lo = (dsv.is_slice && dsv.slice_base) ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dlen : vir_fmt(arena, "(bvadd %s %s)", f_lo, dlen);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                const char *cond_cp = fallible_cp
                    ? vir_fmt(arena, "(and %s (and (bvule %s _vk) (bvult _vk %s)))", eq_len, f_lo, f_hi)
                    : vir_fmt(arena, "(and (bvule %s _vk) (bvult _vk %s))", f_lo, f_hi);
                const char *sk = vir_fmt(arena, "(bvadd %s (bvsub _vk %s))", sbase, f_lo);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                if (!dsv.is_stride && !ssv.is_stride) {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (= (select %s _vk) (ite %s (select %s %s) (select %s _vk))))))",
                        pc, na, cond_cp, src_arr, sk, dst_arr));
                }
                uses_arrays = 1;
                vals[dl].sym = na;
                if (dsv.is_array && dsv.is_scalar_arr) {
                    VirVal nv = vir_val_clone_elems_copy(arena, &vals[dl]);
                    for (uint64_t k = 0; k < nv.array_len; ++k) {
                        const char *en = vir_fmt(arena, "_ae%u", aseq++);
                        if (ssv.is_stride) {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        en, vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                        } else {
                            const char *ek_s = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)k);
                            const char *old_e = vir_val_get_elem(&nv, (uint32_t)k) ? vir_val_get_elem(&nv, (uint32_t)k)
                                : vir_fmt(arena, "(select %s %s)", dst_arr, ek_s);
                            const char *ck = fallible_cp
                                ? vir_fmt(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))", eq_len, f_lo, ek_s, ek_s, f_hi)
                                : vir_fmt(arena, "(and (bvule %s %s) (bvult %s %s))", f_lo, ek_s, ek_s, f_hi);
                            const char *srk = vir_fmt(arena, "(bvadd %s (bvsub %s %s))", sbase, ek_s, f_lo);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (ite %s (select %s %s) %s))",
                                                        en, vir_sort_str(arena, mode, nv.width, nv.is_bool),
                                                        ck, src_arr, srk, old_e));
                        }
                        nv.elems[k] = en;
                    }
                    vals[dl] = nv;
                }
                uint32_t bl = (dsv.is_slice && dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc)
                    ? dsv.slice_src_local
                    : (in->arg_count >= 1 && in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc
                       ? in->args[0].path.root_local : MIR_NO_LOCAL);
                if (bl != MIR_NO_LOCAL && bl != dl && vals[bl].valid) {
                    if (vals[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            if (dsv.is_stride || ssv.is_stride) {
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            en, vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                            } else {
                                const char *ek_s = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)k);
                                const char *old_e = vir_val_get_elem(&nv, (uint32_t)k) ? vir_val_get_elem(&nv, (uint32_t)k)
                                    : vir_fmt(arena, "(select %s %s)", dst_arr, ek_s);
                                const char *ck = fallible_cp
                                    ? vir_fmt(arena, "(and %s (and (bvule %s %s) (bvult %s %s)))", eq_len, f_lo, ek_s, ek_s, f_hi)
                                    : vir_fmt(arena, "(and (bvule %s %s) (bvult %s %s))", f_lo, ek_s, ek_s, f_hi);
                                const char *srk = vir_fmt(arena, "(bvadd %s (bvsub %s %s))", sbase, ek_s, f_lo);
                                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (ite %s (select %s %s) %s))",
                                                            en, vir_sort_str(arena, mode, nv.width, nv.is_bool),
                                                            ck, src_arr, srk, old_e));
                            }
                            nv.elems[k] = en;
                        }
                        vals[bl] = nv;
                    }
                    vals[bl].sym = na;
                    vir_invalidate_slice_deps(vals, lc, bl, dl);
                }
                vir_invalidate_slice_deps(vals, lc, dl, dl);
                if (fallible_cp) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                tag, eq_len));
                    vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
                break;
            }

            case MIR_OP_SLICE_SORT: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].valid)
                    goto unsupp;
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = vals[dl];
                if (!dsv.is_slice || dsv.is_stride || dsv.is_opaque_elem) goto unsupp;
                const char *f_lo = dsv.slice_base ? dsv.slice_base : "(_ bv0 64)";
                const char *f_hi = !strcmp(f_lo, "(_ bv0 64)")
                    ? dsv.slice_len : vir_fmt(arena, "(bvadd %s %s)", f_lo, dsv.slice_len);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *asort = vir_arr_sort_str(arena, dsv.width, dsv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena,
                    "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (or (bvult _vk %s) (bvuge _vk %s)) (= (select %s _vk) (select %s _vk))))))",
                    pc, f_lo, f_hi, na, dsv.sym));
                if (dsv.is_bool) {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (and (bvule %s _vk) (bvult (bvadd _vk (_ bv1 64)) %s) (bvult _vk %s)) (=> (select %s _vk) (select %s (bvadd _vk (_ bv1 64))))))))",
                        pc, f_lo, f_hi, f_hi, na, na));
                } else {
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (=> %s (forall ((_vk (_ BitVec 64))) (=> (and (bvule %s _vk) (bvult (bvadd _vk (_ bv1 64)) %s) (bvult _vk %s)) (%s (select %s _vk) (select %s (bvadd _vk (_ bv1 64))))))))",
                        pc, f_lo, f_hi, f_hi, dsv.is_signed ? "bvsle" : "bvule", na, na));
                }
                if (sp_cnt == sp_cap) {
                    sp_cap = sp_cap ? sp_cap * 2u : 8u;
                    void *np = arena_alloc(arena, sizeof(*sp_edges) * sp_cap);
                    if (sp_cnt) memcpy(np, sp_edges, sizeof(*sp_edges) * sp_cnt);
                    sp_edges = np;
                }
                sp_edges[sp_cnt].prev_arr = dsv.sym;
                sp_edges[sp_cnt].next_arr = na;
                sp_edges[sp_cnt].lo_sym = f_lo;
                sp_edges[sp_cnt].hi_sym = f_hi;
                sp_edges[sp_cnt].is_full = dsv.is_full_sub;
                sp_edges[sp_cnt].full_len = (dsv.is_full_sub && dsv.slice_src_local != MIR_NO_LOCAL &&
                                             dsv.slice_src_local < lc && vals[dsv.slice_src_local].is_slice)
                    ? vals[dsv.slice_src_local].slice_len
                    : (dsv.is_full_sub && dsv.slice_src_local != MIR_NO_LOCAL &&
                       dsv.slice_src_local < lc && vals[dsv.slice_src_local].is_array
                       ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)vals[dsv.slice_src_local].array_len)
                       : dsv.slice_len);
                sp_cnt++;
                uses_arrays = 1;
                vals[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc &&
                    vals[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (vals[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            const char *en = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s (_ bv%llu 64)))",
                                                        en, vir_sort_str(arena, mode, nv.width, nv.is_bool),
                                                        na, (unsigned long long)k));
                            nv.elems[k] = en;
                        }
                        vals[bl] = nv;
                    }
                    vals[bl].sym = na;
                    vir_invalidate_slice_deps(vals, lc, bl, dl);
                }
                vir_invalidate_slice_deps(vals, lc, dl, dl);
                break;
            }

            case MIR_OP_SLICE_COMPARE: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc)
                    goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.is_opaque_elem || rv.is_opaque_elem ||
                    (!lv.is_slice && !lv.is_array) || (!rv.is_slice && !rv.is_array))
                    goto unsupp;
                if (lv.width != rv.width || lv.is_bool != rv.is_bool) goto unsupp;
                const char *ll = lv.is_slice ? lv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)lv.array_len);
                const char *rl = rv.is_slice ? rv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)rv.array_len);
                const char *lb = lv.is_slice && lv.slice_base ? lv.slice_base : "(_ bv0 64)";
                const char *rb = rv.is_slice && rv.slice_base ? rv.slice_base : "(_ bv0 64)";
                const char *la = lv.sym, *ra = rv.sym;
                if (lv.is_array && lv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    la = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = lv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", lv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, lv.width, lv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", la, vir_arr_sort_str(arena, lv.width, lv.is_bool));
                    for (uint64_t k = 0; k < lv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < lv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&lv, (uint32_t)k) ? vir_val_get_elem(&lv, (uint32_t)k) : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                if (rv.is_array && rv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    ra = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = rv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", rv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, rv.width, rv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", ra, vir_arr_sort_str(arena, rv.width, rv.is_bool));
                    for (uint64_t k = 0; k < rv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < rv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&rv, (uint32_t)k) ? vir_val_get_elem(&rv, (uint32_t)k) : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                const char *ak = !strcmp(lb, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", lb);
                const char *bk = !strcmp(rb, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", rb);
                const char *eq_pred = vir_fmt(arena, "(and (= %s %s) (forall ((_vk (_ BitVec 64))) (=> (bvult _vk %s) (= (select %s %s) (select %s %s)))))",
                                              ll, rl, ll, la, ak, ra, bk);
                const char *csym = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", csym));
                if (in->int_imm != 0 || in->sub_op == MIR_CMP_EQ) {
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s %s)))", pc, csym, eq_pred));
                } else if (in->sub_op == MIR_CMP_NE) {
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s (not %s))))", pc, csym, eq_pred));
                } else {
                    int rev = (in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE);
                    int inc = (in->sub_op == MIR_CMP_LE || in->sub_op == MIR_CMP_GE);
                    const char *x_a = rev ? ra : la, *x_b = rev ? rb : lb, *x_l = rev ? rl : ll;
                    const char *y_a = rev ? la : ra, *y_b = rev ? lb : rb, *y_l = rev ? ll : rl;
                    const char *xp = !strcmp(x_b, "(_ bv0 64)") ? "_vp" : vir_fmt(arena, "(bvadd %s _vp)", x_b);
                    const char *yp = !strcmp(y_b, "(_ bv0 64)") ? "_vp" : vir_fmt(arena, "(bvadd %s _vp)", y_b);
                    const char *xk = !strcmp(x_b, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", x_b);
                    const char *yk = !strcmp(y_b, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", y_b);
                    const char *el_lt = lv.is_bool
                        ? vir_fmt(arena, "(and (not (select %s %s)) (select %s %s))", x_a, xp, y_a, yp)
                        : vir_fmt(arena, "(%s (select %s %s) (select %s %s))", lv.is_signed ? "bvslt" : "bvult", x_a, xp, y_a, yp);
                    const char *lt_pred = vir_fmt(arena,
                        "(exists ((_vp (_ BitVec 64))) (and (bvule _vp %s) (bvule _vp %s) "
                        "(forall ((_vk (_ BitVec 64))) (=> (bvult _vk _vp) (= (select %s %s) (select %s %s)))) "
                        "(or (and (= _vp %s) (bvult _vp %s)) (and (bvult _vp %s) (bvult _vp %s) %s))))",
                        x_l, y_l, x_a, xk, y_a, yk, x_l, y_l, x_l, y_l, el_lt);
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (= %s %s)))",
                                                pc, csym, inc ? vir_fmt(arena, "(or %s %s)", lt_pred, eq_pred) : lt_pred));
                }
                uses_arrays = 1;
                vals[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_SLICE_QUERY: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc)
                    goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid || sv.is_opaque_elem || (!sv.is_slice && !sv.is_array) || !vals[in->src2_path.root_local].valid)
                    goto unsupp;
                const char *needle = vir_bv_coerce(arena, &vals[in->src2_path.root_local], sv.width, sv.is_bool);
                if (!needle) goto unsupp;
                const char *slen = sv.is_slice ? sv.slice_len : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                const char *b0 = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                const char *arr = sv.sym;
                if (sv.is_array && sv.is_scalar_arr) {
                    const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                    arr = vir_fmt(arena, "_ae%u", aseq++);
                    const char *z = sv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", sv.width);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, sv.width, sv.is_bool)));
                    char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                    fprintf(af, "(define-fun %s () %s ", arr, vir_arr_sort_str(arena, sv.width, sv.is_bool));
                    for (uint64_t k = 0; k < sv.array_len; ++k) fputs("(store ", af);
                    fputs(base_a, af);
                    for (uint64_t k = 0; k < sv.array_len; ++k)
                        fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                vir_val_get_elem(&sv, (uint32_t)k) ? vir_val_get_elem(&sv, (uint32_t)k) : z);
                    fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                }
                const char *ak = !strcmp(b0, "(_ bv0 64)") ? "_vk" : vir_fmt(arena, "(bvadd %s _vk)", b0);
                const char *f_hi = !strcmp(b0, "(_ bv0 64)") ? slen : vir_fmt(arena, "(bvadd %s %s)", b0, slen);
                uses_arrays = 1;
                if (in->int_imm == MIR_SLICE_CONTAINS) {
                    const char *csym = vir_fmt(arena, "_s%u", seq++);
                    const char *wsym = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", csym));
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", wsym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (and (bvult %s %s) (= (select %s %s) %s))))",
                                                pc, csym, wsym, slen, arr,
                                                !strcmp(b0, "(_ bv0 64)") ? wsym : vir_fmt(arena, "(bvadd %s %s)", b0, wsym),
                                                needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (not %s) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, csym, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d <= sp_cnt && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (sc_snaps[si].is_contains && !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].base_sym, b0) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, csym, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].base_sym = b0; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = csym;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 1; sc_snaps[sc_cnt].is_find = 0;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_FIND) {
                    const char *tsym = vir_fmt(arena, "_s%u", seq++);
                    const char *isym = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", tsym));
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", isym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (or (= %s (_ bv0 64)) (= %s (_ bv1 64)))))",
                                                pc, tsym, tsym));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s (= %s (_ bv1 64))) (and (bvult %s %s) (= (select %s %s) %s))))",
                                                pc, tsym, isym, slen, arr,
                                                !strcmp(b0, "(_ bv0 64)") ? isym : vir_fmt(arena, "(bvadd %s %s)", b0, isym),
                                                needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv1 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, tsym, isym, arr, ak, needle));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv0 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, tsym, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d <= sp_cnt && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (sc_snaps[si].is_find && !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].base_sym, b0) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, tsym, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].base_sym = b0; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = tsym;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 0; sc_snaps[sc_cnt].is_find = 1;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = tsym, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = isym, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                    const char *cnts = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", cnts));
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s (bvule %s %s)))", pc, cnts, slen));
                    strarr_push(&decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (= %s (_ bv0 64)) (bvult _vk %s)) (not (= (select %s %s) %s)))))",
                                                pc, cnts, slen, arr, ak, needle));
                    const char *cur_a = arr;
                    for (uint32_t d = 0; d <= sp_cnt && cur_a; ++d) {
                        for (uint32_t si = 0; si < sc_cnt; ++si) {
                            if (!sc_snaps[si].is_contains && !sc_snaps[si].is_find &&
                                !strcmp(sc_snaps[si].arr_sym, cur_a) &&
                                !strcmp(sc_snaps[si].base_sym, b0) &&
                                !strcmp(sc_snaps[si].len_sym, slen) && !strcmp(sc_snaps[si].needle_sym, needle))
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s %s) (= %s %s)))",
                                                            pc, sc_snaps[si].pc_sym, cnts, sc_snaps[si].res_sym));
                        }
                        const char *prev_a = NULL;
                        for (uint32_t pi = 0; pi < sp_cnt; ++pi) {
                            if (!strcmp(sp_edges[pi].next_arr, cur_a) &&
                                ((!strcmp(sp_edges[pi].lo_sym, b0) && !strcmp(sp_edges[pi].hi_sym, f_hi)) ||
                                 (sp_edges[pi].is_full && !strcmp(b0, "(_ bv0 64)") && !strcmp(sp_edges[pi].full_len, slen)))) {
                                prev_a = sp_edges[pi].prev_arr; break;
                            }
                        }
                        cur_a = prev_a;
                    }
                    if (sc_cnt == sc_cap) {
                        sc_cap = sc_cap ? sc_cap * 2u : 8u;
                        void *np = arena_alloc(arena, sizeof(*sc_snaps) * sc_cap);
                        if (sc_cnt) memcpy(np, sc_snaps, sizeof(*sc_snaps) * sc_cnt);
                        sc_snaps = np;
                    }
                    sc_snaps[sc_cnt].arr_sym = arr; sc_snaps[sc_cnt].base_sym = b0; sc_snaps[sc_cnt].len_sym = slen;
                    sc_snaps[sc_cnt].needle_sym = needle; sc_snaps[sc_cnt].res_sym = cnts;
                    sc_snaps[sc_cnt].pc_sym = pc; sc_snaps[sc_cnt].is_contains = 0; sc_snaps[sc_cnt].is_find = 0;
                    sc_cnt++;
                    vals[in->dst_local] = (VirVal){ .sym = cnts, .width = 64, .is_signed = 0, .valid = 1 };
                } else goto unsupp;
                break;
            }

            case MIR_OP_VEC_EDIT: {
                unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
                unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec) goto unsupp;
                uint32_t vl = in->dst_path.root_local;
                VirVal vv = vals[vl];
                if (vv.is_opaque_elem) {
                    if (kind != MIR_VEC_DRAIN) goto unsupp;
                    const char *added = "(_ bv0 64)";
                    const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                    const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                    if (!vir_resolve_vec_edit_bounds(arena, in, vals, lc, vv.slice_len, vv.vec_cap, added,
                                                     kind, flags, &lo, &hi, &step_s, &has_step,
                                                     &new_len_expr, &bounds, &fits_cap))
                        goto unsupp;
                    int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                    if (!fallible) {
                        const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, bounds, pc_assume);
                    }
                    const MirType *vty_ve = mir_resolve_path_type(mod, fn, &in->dst_path);
                    if (check_no_abort && vty_ve && vty_ve->inner &&
                        mir_type_has_unverified_destructor(mod, fn, vty_ve->inner)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "destructor_safety", pc, entry_vals, vals, "false", pc_assume);
                    }
                    if (fn->assurance.is_total && vty_ve && vty_ve->inner &&
                        vir_elem_dtor_not_total(mod, vty_ve->inner)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_TERMINATION, "implicit destructor", pc, entry_vals, vals, "false", pc_assume);
                    }
                    if (vty_ve && vty_ve->inner && mir_type_has_impure_destructor(mod, vty_ve->inner)) {
                        vir_havoc_globals(arena, fn, vals, lc, mode, &seq, &aseq, &decls, &uses_arrays);
                    }
                    const char *nl = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)",
                                                nl, fallible ? vir_fmt(arena, "(ite %s %s %s)", bounds, new_len_expr, vv.slice_len) : new_len_expr));
                    vals[vl].slice_len = nl;
                    if (fallible) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                    tag, bounds));
                        vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                        .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                    }
                    break;
                }
                const char *added = NULL, *ins_v = NULL, *src_arr = NULL, *src_base = "(_ bv0 64)";
                if (kind == MIR_VEC_DRAIN) {
                    added = "(_ bv0 64)";
                } else if (kind == MIR_VEC_INSERT) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) goto unsupp;
                    ins_v = vir_bv_coerce(arena, &vals[in->src_path.root_local], vv.width, vv.is_bool);
                    if (!ins_v) goto unsupp;
                    added = "(_ bv1 64)";
                } else if (kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) goto unsupp;
                    VirVal ssv = vals[in->src_path.root_local];
                    if (!ssv.valid || (!ssv.is_slice && !ssv.is_array) ||
                        ssv.width != vv.width || ssv.is_bool != vv.is_bool) goto unsupp;
                    added = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    src_base = ssv.is_slice && ssv.slice_base ? ssv.slice_base : "(_ bv0 64)";
                    src_arr = ssv.sym;
                    if (ssv.is_array && ssv.is_scalar_arr) {
                        const char *base_a = vir_fmt(arena, "_ae%u", aseq++);
                        src_arr = vir_fmt(arena, "_ae%u", aseq++);
                        const char *z = ssv.is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", ssv.width);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", base_a, vir_arr_sort_str(arena, ssv.width, ssv.is_bool)));
                        char *ab = NULL; size_t asz = 0; FILE *af = open_memstream(&ab, &asz);
                        fprintf(af, "(define-fun %s () %s ", src_arr, vir_arr_sort_str(arena, ssv.width, ssv.is_bool));
                        for (uint64_t k = 0; k < ssv.array_len; ++k) fputs("(store ", af);
                        fputs(base_a, af);
                        for (uint64_t k = 0; k < ssv.array_len; ++k)
                            fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                                    vir_val_get_elem(&ssv, (uint32_t)k) ? vir_val_get_elem(&ssv, (uint32_t)k) : z);
                        fputc(')', af); fclose(af); strarr_push(&decls, arena_strdup(arena, ab)); free(ab);
                    }
                } else goto unsupp;
                const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                if (!vir_resolve_vec_edit_bounds(arena, in, vals, lc, vv.slice_len, vv.vec_cap, added,
                                                 kind, flags, &lo, &hi, &step_s, &has_step,
                                                 &new_len_expr, &bounds, &fits_cap))
                    goto unsupp;
                int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                const char *ok_sym = bounds;
                if (!fallible) {
                    const char *pred = (kind == MIR_VEC_DRAIN) ? bounds : fits_cap;
                    const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_vals, vals, pred, pc_assume);
                } else if (kind != MIR_VEC_DRAIN) {
                    const char *ov = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", ov));
                    const char *nw = (kind == MIR_VEC_DRAIN) ? "true" : vir_fmt(arena, "(bvuge %s %s)", new_len_expr, added);
                    strarr_push(&decls, vir_fmt(arena, "(assert (= %s (and %s %s (bvule %s (_ bv9223372036854775807 64)))))",
                                                ov, bounds, nw, new_len_expr));
                    ok_sym = ov;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = (fallible && kind != MIR_VEC_DRAIN) ? vir_fmt(arena, "_s%u", seq++) : vv.vec_cap;
                const char *asort = vir_arr_sort_str(arena, vv.width, vv.is_bool);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", na, asort));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) %s)",
                                            nl, fallible ? vir_fmt(arena, "(ite %s %s %s)", ok_sym, new_len_expr, vv.slice_len) : new_len_expr));
                if (fallible && kind != MIR_VEC_DRAIN) {
                    const char *gc = vir_fmt(arena, "_ae%u", aseq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", gc));
                    strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", gc, new_len_expr));
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (ite (bvugt %s %s) %s %s) %s))",
                                                nc, ok_sym, new_len_expr, vv.vec_cap, gc, vv.vec_cap, vv.vec_cap));
                }
                const char *eff_pc = fallible ? vir_fmt(arena, "(and %s %s)", pc, ok_sym) : pc;
                if (kind == MIR_VEC_DRAIN && step_s) {
                    const char *zero = "(_ bv0 64)", *one = "(_ bv1 64)";
                    const char *neg = vir_fmt(arena, "(bvslt %s %s)", step_s, zero);
                    const char *mag = vir_fmt(arena, "(ite %s (bvneg %s) %s)", neg, step_s, step_s);
                    const char *smag = vir_fmt(arena, "(ite (= %s %s) %s %s)", mag, zero, one, mag);
                    const char *sm1 = vir_fmt(arena, "(ite (bvugt %s %s) (bvsub %s %s) %s)", smag, one, smag, one, one);
                    const char *span = vir_fmt(arena, "(bvsub %s %s)", hi, lo);
                    const char *rem_cnt = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                                  lo, hi, zero, one, span, one, smag);
                    const char *kept_mid = vir_fmt(arena, "(bvsub %s %s)", span, rem_cnt);
                    const char *koff = vir_fmt(arena, "(bvsub _vk %s)", lo);
                    const char *pos_idx = vir_fmt(arena, "(bvadd %s (bvadd (bvmul (bvudiv %s %s) %s) (bvadd (bvurem %s %s) %s)))",
                                                  lo, koff, sm1, smag, koff, sm1, one);
                    const char *rem0 = vir_fmt(arena, "(bvurem (bvsub (bvsub %s %s) %s) %s)", hi, one, lo, smag);
                    const char *km = vir_fmt(arena, "(bvsub %s %s)", koff, rem0);
                    const char *neg_idx = vir_fmt(arena, "(ite (bvult %s %s) (bvadd %s %s) (bvadd (bvadd (bvadd %s %s) %s) (bvadd (bvmul (bvudiv %s %s) %s) (bvurem %s %s))))",
                                                  koff, rem0, lo, koff, lo, rem0, one, km, sm1, smag, km, sm1);
                    const char *s_idx = vir_fmt(arena, "(ite %s %s %s)", neg, neg_idx, pos_idx);
                    const char *mid_hi = vir_fmt(arena, "(bvadd %s %s)", lo, kept_mid);
                    const char *strided_val = vir_fmt(arena, "(ite (bvult _vk %s) (select %s _vk) (ite (bvult _vk %s) (select %s %s) (select %s (bvadd %s (bvsub _vk %s)))))",
                                                      lo, vv.sym, mid_hi, vv.sym, s_idx, vv.sym, hi, mid_hi);
                    const char *contig_val = vir_fmt(arena, "(ite (bvult _vk %s) (select %s _vk) (select %s (bvadd %s (bvsub _vk %s))))",
                                                     lo, vv.sym, vv.sym, hi, lo);
                    const char *body_v = strcmp(has_step, "false") == 0 ? contig_val
                        : vir_fmt(arena, "(ite %s %s %s)", has_step, strided_val, contig_val);
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (bvult _vk %s)) (= (select %s _vk) %s))))",
                        eff_pc, new_len_expr, na, body_v));
                } else {
                    const char *lo_plus_add = vir_fmt(arena, "(bvadd %s %s)", lo, added);
                    const char *mid_v = ins_v ? ins_v
                        : (src_arr ? vir_fmt(arena, "(select %s (bvadd %s (bvsub _vk %s)))", src_arr, src_base, lo)
                                   : vir_fmt(arena, "(select %s _vk)", vv.sym));
                    const char *suf_v = vir_fmt(arena, "(select %s (bvadd %s (bvsub _vk %s)))", vv.sym, hi, lo_plus_add);
                    strarr_push(&decls, vir_fmt(arena,
                        "(assert (forall ((_vk (_ BitVec 64))) (=> (and %s (bvult _vk %s)) (= (select %s _vk) "
                        "(ite (bvult _vk %s) (select %s _vk) (ite (bvult _vk %s) %s %s))))))",
                        eff_pc, new_len_expr, na, lo, vv.sym, lo_plus_add, mid_v, suf_v));
                }
                if (fallible)
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> (and %s (not %s)) (= %s %s)))", pc, ok_sym, na, vv.sym));
                uses_arrays = 1;
                vals[vl].sym = na; vals[vl].slice_len = nl; vals[vl].vec_cap = nc;
                if (fallible) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))",
                                                tag, ok_sym));
                    vals[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                    .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
                break;
            }

            case MIR_OP_VEC_NEW: {
                uint32_t ew = 0; int es = 0, eb = 0;
                if (in->dst_local >= lc || !vir_vec_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) goto unsupp;
                const char *vs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", vs, vir_arr_sort_str(arena, ew, eb)));
                vals[in->dst_local] = (VirVal){ .sym = vs, .width = ew, .is_signed = es, .is_bool = eb,
                                                .is_slice = 1, .is_vec = 1, .slice_len = "(_ bv0 64)",
                                                .slice_base = "(_ bv0 64)", .vec_cap = "(_ bv0 64)",
                                                .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                break;
            }

            case MIR_OP_VEC_CAPACITY:
                if (in->dst_local < lc && in->has_src_path && in->src_path.proj_count == 0 &&
                    in->src_path.root_local < lc && vals[in->src_path.root_local].is_vec) {
                    vals[in->dst_local] = (VirVal){ .sym = vals[in->src_path.root_local].vec_cap,
                                                    .width = 64, .is_signed = 1, .valid = 1 };
                } else goto unsupp;
                break;

            case MIR_OP_VEC_RESERVE: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec || vals[in->dst_path.root_local].is_opaque_elem ||
                    !in->has_src_path || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                if ((check_no_abort && !fn->assurance.is_abort_on_oom && in->dst_local == MIR_NO_LOCAL) ||
                    fn->assurance.is_strong_fault_rollback) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_REQUIRES, "vec_reserve", pc,
                               entry_vals, vals, "false", pc_assume);
                }
                uint32_t vl = in->dst_path.root_local;
                const char *req = vals[in->src_path.root_local].sym;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const char *vr = vir_fmt(arena, "_s%u", seq++);
                    const char *nc = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", vr));
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite (and %s (bvult %s %s)) %s %s))",
                                                nc, vr, vals[vl].vec_cap, req, req, vals[vl].vec_cap));
                    vals[vl].vec_cap = nc;
                    vals[in->dst_local] = (VirVal){ .sym = vr, .width = 1, .is_bool = 1, .valid = 1 };
                } else {
                    const char *nc = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite (bvult %s %s) %s %s))",
                                                nc, vals[vl].vec_cap, req, req, vals[vl].vec_cap));
                    vals[vl].vec_cap = nc;
                }
                break;
            }

            case MIR_OP_VEC_PUSH: {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !vals[in->dst_path.root_local].is_vec || vals[in->dst_path.root_local].is_opaque_elem ||
                    !in->has_src_path || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].valid) goto unsupp;
                uint32_t vl = in->dst_path.root_local;
                const char *olen = vals[vl].slice_len;
                const char *ocap = vals[vl].vec_cap;
                if (check_no_abort && !fn->assurance.is_abort_on_oom) {
                    const char *room = ocap ? vir_fmt(arena, "(bvult %s %s)", olen, ocap) : "false";
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_push_cap=%s", olen), pc,
                               entry_vals, vals, room, pc_assume);
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_OVERFLOW, vir_fmt(arena, "vec_push=%s", olen), pc,
                       entry_vals, vals, vir_fmt(arena, "(bvult %s (_ bv18446744073709551615 64))", olen), pc_assume);
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (store %s %s %s))",
                                            na, vir_arr_sort_str(arena, vals[vl].width, vals[vl].is_bool),
                                            vals[vl].sym, olen, vals[in->src_path.root_local].sym));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvadd %s (_ bv1 64)))", nl, olen));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite (bvult %s %s) %s %s))",
                                            nc, vals[vl].vec_cap, nl, nl, vals[vl].vec_cap));
                vals[vl].sym = na; vals[vl].slice_len = nl; vals[vl].vec_cap = nc;
                break;
            }

            case MIR_OP_VEC_POP: {
                if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !vals[in->src_path.root_local].is_vec || vals[in->src_path.root_local].is_opaque_elem) goto unsupp;
                uint32_t vl = in->src_path.root_local;
                const char *olen = vals[vl].slice_len;
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_SUB, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_pop=%s", olen), pc,
                       entry_vals, vals, vir_fmt(arena, "(bvugt %s (_ bv0 64))", olen), pc_assume);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *ev = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (bvsub %s (_ bv1 64)))", nl, olen));
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s (select %s %s))",
                                            ev, vir_sort_str(arena, mode, vals[vl].width, vals[vl].is_bool),
                                            vals[vl].sym, nl));
                vals[vl].slice_len = nl;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    vals[in->dst_local] = (VirVal){ .sym = ev, .width = vals[vl].width,
                                                    .is_signed = vals[vl].is_signed, .is_bool = vals[vl].is_bool, .valid = 1 };
                break;
            }

            case MIR_OP_UNOP: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !vals[in->src_path.root_local].valid) goto unsupp;
                if (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op)) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (sv.is_float) {
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, sv.width));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = sv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                const char *expr = (in->sub_op == MIR_UN_NOT && sv.is_bool) ? vir_fmt(arena, "(not %s)", sv.sym)
                                 : (in->sub_op == MIR_UN_BNOT && !sv.is_bool) ? vir_fmt(arena, "(bvnot %s)", sv.sym)
                                 : (in->sub_op == MIR_UN_NEG && !sv.is_bool) ? (mode == VIR_ARITH_MATH_INT ? vir_fmt(arena, "(- %s)", sv.sym) : vir_fmt(arena, "(bvneg %s)", sv.sym))
                                 : NULL;
                if (!expr) goto unsupp;
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                            res_sym, vir_sort_str(arena, mode, sv.width, sv.is_bool), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = sv.width, .is_signed = sv.is_signed, .is_bool = sv.is_bool, .valid = 1 };
                break;
            }

            case MIR_OP_CHECKED_BINOP:
            case MIR_OP_WRAP_BINOP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                if (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op)) goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.width != rv.width) goto unsupp;
                if (lv.is_bool && rv.is_bool) {
                    if (in->op != MIR_OP_WRAP_BINOP) goto unsupp;
                    const char *bop = (in->sub_op == MIR_BIN_AND) ? "and"
                                    : (in->sub_op == MIR_BIN_OR)  ? "or"
                                    : (in->sub_op == MIR_BIN_XOR) ? "xor" : NULL;
                    if (!bop) goto unsupp;
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (%s %s %s))",
                                                res_sym, bop, lv.sym, rv.sym));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    break;
                }
                if (lv.is_bool || rv.is_bool) goto unsupp;
                if (lv.is_float || rv.is_float) {
                    if (mode == VIR_ARITH_MATH_INT) goto unsupp;
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, lv.width));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = lv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                uint32_t w = lv.width; int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                const char *expr = NULL;
                uint32_t ob_assume = pc_assume;
                int is_chk = (in->op == MIR_OP_CHECKED_BINOP);

                if (mode == VIR_ARITH_MATH_INT) {
                    const char *slo = vir_smt_signed_min(arena, w);
                    const char *shi = vir_smt_signed_max(arena, w);
                    const char *uhi = vir_smt_unsigned_max(arena, w);
                    if (in->sub_op == MIR_BIN_ADD) {
                        expr = vir_fmt(arena, "(+ %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(<= %s %s)", expr, uhi);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_SUB) {
                        expr = vir_fmt(arena, "(- %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(>= %s 0)", expr);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_MUL) {
                        expr = vir_fmt(arena, "(* %s %s)", lv.sym, rv.sym);
                        if (is_chk) {
                            const char *pred = sgn
                                ? vir_fmt(arena, "(and (<= %s %s) (<= %s %s))", slo, expr, expr, shi)
                                : vir_fmt(arena, "(<= %s %s)", expr, uhi);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                        }
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        if (sgn) {
                            snprintf(err_buf, err_cap,
                                     "vir: signed div/mod in '%s' bb%u:i%u requires VIR_ARITH_BV (Euclidean Int div/mod differs from truncating machine semantics)",
                                     fn->name, bi, ii);
                            free(decls.items); free(obs.items); return 0;
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s 0)", rv.sym), ob_assume);
                        expr = vir_fmt(arena, "(%s %s %s)", in->sub_op == MIR_BIN_DIV ? "div" : "mod", lv.sym, rv.sym);
                    } else goto unsupp;
                } else {
                    const char *bop = NULL;
                    switch (in->sub_op) {
                    case MIR_BIN_ADD: bop = "bvadd"; break;
                    case MIR_BIN_SUB: bop = "bvsub"; break;
                    case MIR_BIN_MUL: bop = "bvmul"; break;
                    case MIR_BIN_DIV: bop = sgn ? "bvsdiv" : "bvudiv"; break;
                    case MIR_BIN_MOD: bop = sgn ? "bvsrem" : "bvurem"; break;
                    case MIR_BIN_AND: bop = "bvand"; break;
                    case MIR_BIN_OR:  bop = "bvor";  break;
                    case MIR_BIN_XOR: bop = "bvxor"; break;
                    case MIR_BIN_SHL: bop = "bvshl"; break;
                    case MIR_BIN_SHR: bop = sgn ? "bvashr" : "bvlshr"; break;
                    default: goto unsupp;
                    }
                    if (is_chk && in->sub_op == MIR_BIN_ADD) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvslt (bvadd %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvsge (bvadd %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w, lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge (bvadd %s %s) %s)", lv.sym, rv.sym, lv.sym);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_SUB) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(and (=> (and (bvslt %s (_ bv0 %u)) (bvsge %s (_ bv0 %u))) (bvslt (bvsub %s %s) (_ bv0 %u))) (=> (and (bvsge %s (_ bv0 %u)) (bvslt %s (_ bv0 %u))) (bvsge (bvsub %s %s) (_ bv0 %u))))",
                                      lv.sym, w, rv.sym, w, lv.sym, rv.sym, w, lv.sym, w, rv.sym, w, lv.sym, rv.sym, w)
                            : vir_fmt(arena, "(bvuge %s %s)", lv.sym, rv.sym);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (is_chk && in->sub_op == MIR_BIN_MUL) {
                        const char *pred = sgn
                            ? vir_fmt(arena, "(= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) (bvmul %s %s)))",
                                      w, lv.sym, w, rv.sym, w, lv.sym, rv.sym)
                            : vir_fmt(arena, "(= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) (_ bv0 %u))",
                                      2u * w - 1u, w, w, lv.sym, w, rv.sym, w);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_OVERFLOW, opsig, pc, entry_vals, vals, pred, ob_assume);
                    } else if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_DIV0, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(distinct %s (_ bv0 %u))", rv.sym, w), ob_assume);
                        if (sgn) {
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                                   in->line, in->col, VIR_OB_INT_MIN_DIV, opsig, pc, entry_vals, vals,
                                   vir_fmt(arena, "(not (and (= %s %s) (= %s %s)))",
                                           lv.sym, vir_bv_min_signed_str(arena, w),
                                           rv.sym, vir_bv_all_ones_str(arena, w)), ob_assume);
                        } else if (in->sub_op == MIR_BIN_MOD) {
                            strarr_push(&decls, vir_fmt(arena, "(assert (=> (distinct %s (_ bv0 %u)) (bvult (bvurem %s %s) %s)))",
                                                        rv.sym, w, lv.sym, rv.sym, rv.sym));
                            pc_assume |= VIR_ASSUME_EUCLID_UMOD;
                        }
                    } else if (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn,
                               in->line, in->col, VIR_OB_SHIFT_OOB, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(bvult %s (_ bv%u %u))", rv.sym, w, w), ob_assume);
                    }
                    expr = vir_fmt(arena, "(%s %s %s)", bop, lv.sym, rv.sym);
                }

                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () %s %s)",
                                            res_sym, vir_sort_str(arena, mode, w, 0), expr));
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = w, .is_signed = sgn, .is_bool = 0, .valid = 1 };
                break;
            }

            case MIR_OP_CMP: {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) goto unsupp;
                VirVal lv = vals[in->src_path.root_local], rv = vals[in->src2_path.root_local];
                if (!lv.valid || !rv.valid || lv.width != rv.width || lv.is_bool != rv.is_bool ||
                    (!lv.is_bool && lv.is_signed != rv.is_signed)) goto unsupp;
                if (lv.is_bool && in->sub_op != MIR_CMP_EQ && in->sub_op != MIR_CMP_NE) goto unsupp;
                if (lv.is_float || rv.is_float) {
                    const char *cs = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s Bool)", cs));
                    vals[in->dst_local] = (VirVal){ .sym = cs, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    break;
                }
                const char *cop = NULL;
                if (mode == VIR_ARITH_MATH_INT || lv.is_bool) {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = "<"; break;
                    case MIR_CMP_LE: cop = "<="; break;
                    case MIR_CMP_GT: cop = ">"; break;
                    case MIR_CMP_GE: cop = ">="; break;
                    default: goto unsupp;
                    }
                } else {
                    switch (in->sub_op) {
                    case MIR_CMP_EQ: cop = "="; break;
                    case MIR_CMP_NE: cop = "distinct"; break;
                    case MIR_CMP_LT: cop = lv.is_signed ? "bvslt" : "bvult"; break;
                    case MIR_CMP_LE: cop = lv.is_signed ? "bvsle" : "bvule"; break;
                    case MIR_CMP_GT: cop = lv.is_signed ? "bvsgt" : "bvugt"; break;
                    case MIR_CMP_GE: cop = lv.is_signed ? "bvsge" : "bvuge"; break;
                    default: goto unsupp;
                    }
                }
                const char *cs = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (%s %s %s))", cs, cop, lv.sym, rv.sym));
                vals[in->dst_local] = (VirVal){ .sym = cs, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                break;
            }

            case MIR_OP_CAST: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                if (!sv.valid || !vir_scalar_info_ex(fn->locals[in->dst_local].type, &dw, &dsgn, &dib, &disf)) goto unsupp;
                if (sv.is_bool && !dib && !disf) {
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    if (mode == VIR_ARITH_MATH_INT)
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Int (ite %s 1 0))", res_sym, sv.sym));
                    else
                        strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec %u) (ite %s (_ bv1 %u) (_ bv0 %u)))",
                                                    res_sym, dw, sv.sym, dw, dw));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
                    break;
                }
                if (sv.is_bool && dib) {
                    vals[in->dst_local] = sv;
                    break;
                }
                if (!sv.is_bool && !sv.is_float && dib) {
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    const char *z = (mode == VIR_ARITH_MATH_INT) ? "0" : vir_fmt(arena, "(_ bv0 %u)", sv.width);
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (distinct %s %s))", res_sym, sv.sym, z));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    break;
                }
                if (sv.is_bool || dib) goto unsupp;
                if (sv.is_float != disf) {
                    if (check_no_abort && sv.is_float && !disf && in->int_imm == MIR_CAST_CHECKED) {
                        const char *opsig = vir_fmt(arena, "float_to_int=%s:f%u->%c%u",
                                                    sv.sym, sv.width, dsgn ? 'i' : 'u', dw);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                                   in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals, "false", pc_assume);
                    }
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", res_sym, vir_sort_str(arena, mode, dw, 0)));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw,
                                                    .is_signed = disf ? 1 : dsgn, .is_float = disf, .valid = 1 };
                    break;
                }
                if (sv.is_float && disf) {
                    const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec %u))", res_sym, dw));
                    vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = 1, .is_float = 1, .valid = 1 };
                    break;
                }
                const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                            sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                const char *res_sym = vir_fmt(arena, "_s%u", seq++);
                if (mode == VIR_ARITH_MATH_INT) {
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        const char *pred = NULL;
                        if (dsgn) {
                            pred = vir_fmt(arena, "(and (<= %s %s) (<= %s %s))",
                                           vir_smt_signed_min(arena, dw), sv.sym, sv.sym, vir_smt_signed_max(arena, dw));
                        } else {
                            pred = vir_fmt(arena, "(and (<= 0 %s) (<= %s %s))",
                                           sv.sym, sv.sym, vir_smt_unsigned_max(arena, dw));
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals, pred, pc_assume);
                    }
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Int %s)", res_sym, sv.sym));
                } else {
                    const char *ce = (dw == sv.width) ? sv.sym
                                   : (dw > sv.width) ? vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", dw - sv.width, sv.sym)
                                                     : vir_fmt(arena, "((_ extract %u 0) %s)", dw - 1, sv.sym);
                    if (in->int_imm == MIR_CAST_CHECKED) {
                        uint32_t ww = (dw > sv.width ? dw : sv.width) + 1;
                        const char *lw = vir_fmt(arena, "((_ %s_extend %u) %s)", sv.is_signed ? "sign" : "zero", ww - sv.width, sv.sym);
                        const char *rw = vir_fmt(arena, "((_ %s_extend %u) %s)", dsgn ? "sign" : "zero", ww - dw, ce);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", lw, rw), pc_assume);
                    }
                    strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec %u) %s)", res_sym, dw, ce));
                }
                vals[in->dst_local] = (VirVal){ .sym = res_sym, .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
                break;
            }

            case MIR_OP_ENUM_CONSTRUCT: {
                if (in->dst_local >= lc) goto unsupp;
                const MirType *dt = fn->locals[in->dst_local].type;
                const MirEnum *en = NULL;
                if (dt && dt->kind == MIR_TY_OPTION) {
                    if (in->variant_index > 1) goto unsupp;
                    const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                        ? (in->variant_index == 1 ? "1" : "0")
                        : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                    VirVal ov = { .sym = tag_s, .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
                    if (in->variant_index == 1) {
                        if (in->arg_count != 1 || in->args[0].path.proj_count > 0 ||
                            in->args[0].path.root_local >= lc || !vals[in->args[0].path.root_local].valid) goto unsupp;
                        VirVal pv = vir_val_clone_elems_copy(arena, &vals[in->args[0].path.root_local]);
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = pv;
                        ov.res_ok = pv.sym; ov.ok_w = pv.width; ov.ok_sgn = pv.is_signed; ov.ok_bool = pv.is_bool;
                        ov.ok_val = pvc;
                    } else if (in->arg_count != 0) goto unsupp;
                    vals[in->dst_local] = ov;
                    break;
                }
                if (dt && dt->kind == MIR_TY_RESULT) {
                    if (in->variant_index > 1 || in->arg_count != 1) goto unsupp;
                    if (in->args[0].path.proj_count > 0 || in->args[0].path.root_local >= lc ||
                        !vals[in->args[0].path.root_local].valid) goto unsupp;
                    VirVal pv = vir_val_clone_elems_copy(arena, &vals[in->args[0].path.root_local]);
                    if (pv.is_result || pv.is_option) goto unsupp;
                    const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                        ? (in->variant_index == 1 ? "1" : "0")
                        : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                    VirVal rv = { .sym = tag_s, .width = 64, .is_signed = 1, .is_result = 1, .valid = 1 };
                    VirVal *pvc = arena_alloc(arena, sizeof(VirVal));
                    *pvc = pv;
                    if (in->variant_index == 1) {
                        rv.res_ok = pv.sym; rv.ok_w = pv.width; rv.ok_sgn = pv.is_signed; rv.ok_bool = pv.is_bool;
                        rv.ok_val = pvc;
                    } else {
                        rv.res_err = pv.sym; rv.err_w = pv.width; rv.err_sgn = pv.is_signed; rv.err_bool = pv.is_bool;
                        rv.err_val = pvc;
                    }
                    vals[in->dst_local] = rv;
                    break;
                }
                if (vir_enum_info(mod, dt, &en) && in->variant_index < en->variant_count) {
                    const MirEnumVariant *v = &en->variants[in->variant_index];
                    if (in->arg_count != v->payload_count) goto unsupp;
                    const char *tag_s = vir_const_str(arena, mode, v->tag, 64, 1);
                    VirVal ev = { .sym = tag_s, .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
                    if (in->arg_count > 0) {
                        vir_val_alloc_elems(arena, &ev, in->arg_count);
                        for (uint32_t k = 0; k < in->arg_count; ++k) {
                            if (in->args[k].path.proj_count > 0 || in->args[k].path.root_local >= lc ||
                                !vals[in->args[k].path.root_local].valid) goto unsupp;
                            ev.elems[k] = vals[in->args[k].path.root_local].sym;
                        }
                    }
                    vals[in->dst_local] = ev;
                    break;
                }
                goto unsupp;
            }
            case MIR_OP_ENUM_TAG: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (!sv.valid || (!sv.is_result && !sv.is_option && !sv.is_enum)) goto unsupp;
                vals[in->dst_local] = (VirVal){ .sym = sv.sym, .width = 64, .is_signed = 1, .valid = 1 };
                break;
            }
            case MIR_OP_ENUM_PAYLOAD: {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc) goto unsupp;
                VirVal sv = vals[in->src_path.root_local];
                if (sv.valid && sv.is_enum && sv.en && in->variant_index < sv.en->variant_count &&
                    in->field_index < sv.en->variants[in->variant_index].payload_count) {
                    const char *ps = vir_val_get_elem(&sv, in->field_index);
                    const MirType *pt = sv.en->variants[in->variant_index].payload_types[in->field_index];
                    const MirEnum *sub_en = NULL;
                    if (vir_enum_info(mod, pt, &sub_en)) {
                        if (!ps) {
                            ps = vir_fmt(arena, "_ep%u", seq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, 64, 0)));
                        }
                        vals[in->dst_local] = (VirVal){ .sym = ps, .width = 64, .is_signed = 1,
                                                        .is_enum = 1, .en = sub_en, .valid = 1 };
                        break;
                    }
                    uint32_t pw = 0; int psgn = 0, pb = 0;
                    if (!vir_scalar_info_ex(pt, &pw, &psgn, &pb, NULL))
                        goto unsupp;
                    if (!ps) {
                        ps = vir_fmt(arena, "_ep%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ps, vir_sort_str(arena, mode, pw, pb)));
                    }
                    vals[in->dst_local] = (VirVal){ .sym = ps, .width = pw, .is_signed = psgn, .is_bool = pb, .valid = 1 };
                    break;
                }
                if (!sv.valid || in->variant_index > 1 || (!sv.is_result && !sv.is_option)) goto unsupp;
                if (in->variant_index == 1 && sv.ok_val)
                    vals[in->dst_local] = vir_val_clone_elems_copy(arena, sv.ok_val);
                else if (in->variant_index == 1 && sv.res_ok)
                    vals[in->dst_local] = (VirVal){ .sym = sv.res_ok, .width = sv.ok_w,
                                                    .is_signed = sv.ok_sgn, .is_bool = sv.ok_bool, .valid = 1 };
                else if (in->variant_index == 0 && sv.is_result && sv.err_val)
                    vals[in->dst_local] = vir_val_clone_elems_copy(arena, sv.err_val);
                else if (in->variant_index == 0 && sv.is_result && sv.res_err)
                    vals[in->dst_local] = (VirVal){ .sym = sv.res_err, .width = sv.err_w,
                                                    .is_signed = sv.err_sgn, .is_bool = sv.err_bool, .valid = 1 };
                else goto unsupp;
                break;
            }

            case MIR_OP_CALL: {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                if (!callee || in->arg_count != callee->param_count) goto unsupp;
                if (callee->is_extern) {
                    if (check_no_abort && !callee->is_stdc_builtin &&
                        !mir_trust_runtime_builtin(mod, callee) && !callee->assurance.is_no_abort) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                   in->line, in->col, VIR_OB_REQUIRES,
                                   vir_fmt(arena, "extern=%s", callee->name), pc, entry_vals, vals, "false", pc_assume);
                    }
                    /* Havoc globals and mut/out arguments across extern calls. */
                    for (uint32_t li = 0; li < lc; ++li)
                        if (fn->locals[li].is_global) memset(&vals[li], 0, sizeof(vals[li]));
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < lc) {
                            memset(&vals[rl], 0, sizeof(vals[rl]));
                            vir_invalidate_slice_deps(vals, lc, rl, rl);
                        }
                    }
                    if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        const MirType *dty = fn->locals[in->dst_local].type;
                        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                        if (vir_scalar_info_ex(dty, &w, &sgn, &ib, &isf)) {
                            const char *rs = vir_fmt(arena, "_cr%u", seq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", rs, vir_sort_str(arena, mode, w, ib)));
                            vals[in->dst_local] = (VirVal){ .sym = rs, .width = w, .is_signed = sgn,
                                                            .is_bool = ib, .is_float = isf, .valid = 1 };
                        } else if (vir_slice_info(dty, &w, &sgn, &ib) || vir_stride_info(dty, &w, &sgn, &ib) || vir_vec_info(dty, &w, &sgn, &ib)) {
                            int is_v = (dty->kind == MIR_TY_VEC), is_stv = (dty->kind == MIR_TY_STRIDE);
                            const char *rs = vir_fmt(arena, "_cr%u", seq++);
                            const char *ls = vir_fmt(arena, "%s__len", rs);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", rs, vir_arr_sort_str(arena, w, ib)));
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", ls));
                            strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", ls));
                            const char *cs_ = is_v ? vir_fmt(arena, "%s__cap", rs) : NULL;
                            const char *sp_ = is_stv ? vir_fmt(arena, "%s__step", rs) : NULL;
                            if (is_v) {
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", cs_));
                                strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", cs_, ls));
                            }
                            if (is_stv) {
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", sp_));
                                strarr_push(&decls, vir_fmt(arena, "(assert (distinct %s (_ bv0 64)))", sp_));
                            }
                            vals[in->dst_local] = (VirVal){ .sym = rs, .width = w, .is_signed = sgn, .is_bool = ib,
                                                            .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                                            .slice_len = ls, .slice_base = "(_ bv0 64)",
                                                            .stride_step = sp_, .vec_cap = cs_,
                                                            .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                            uses_arrays = 1;
                        } else {
                            memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        }
                    }
                    break;
                }
                VirVal *pre_args = callee->param_count ? arena_alloc(arena, sizeof(VirVal) * callee->param_count) : NULL;
                uint32_t cs_cap = 16u;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (in->args[ai].path.root_local >= lc) goto unsupp;
                    if (in->args[ai].path.proj_count > 0) {
                        if (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT ||
                            !vir_resolve_proj_val(arena, mod, &vals[in->args[ai].path.root_local],
                                                  &in->args[ai].path, &pre_args[ai]))
                            goto unsupp;
                    } else if (!vals[in->args[ai].path.root_local].valid) {
                        if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->args[ai].path.root_local].type)) {
                            memset(&pre_args[ai], 0, sizeof(pre_args[ai]));
                            continue;
                        }
                        goto unsupp;
                    } else {
                        pre_args[ai] = vir_val_clone_elems_copy(arena, &vals[in->args[ai].path.root_local]);
                    }
                    cs_cap += 4u + (pre_args[ai].is_struct && pre_args[ai].st ? vir_struct_leaf_count(mod, pre_args[ai].st, 0) * 2u : 0u) +
                              (pre_args[ai].is_scalar_arr ? (uint32_t)pre_args[ai].array_len : 0u);
                }
                const MirStruct *ret_st_cap = NULL;
                if (vir_struct_info(mod, callee->ret_type, &ret_st_cap))
                    cs_cap += vir_struct_leaf_count(mod, ret_st_cap, 0) * 2u + 8u;
                else
                    cs_cap += 8u;
                /* Build callee pre-state substitution (scalars, arrays, slices, vecs, strides, structs). */
                DxVar *cv = arena_alloc(arena, sizeof(DxVar) * (callee->param_count + 4u));
                DxSubst *cs = arena_alloc(arena, sizeof(DxSubst) * cs_cap);
                uint32_t cvc = 0, csc = 0;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (!pre_args[ai].valid) continue;
                    DxSort ds;
                    if (!dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds)) {
                        if (pre_args[ai].is_result || pre_args[ai].is_option || pre_args[ai].is_enum || pre_args[ai].is_stride)
                            continue;
                        goto unsupp;
                    }
                    cv[cvc++] = (DxVar){ .name = callee->params[ai].name, .sort = ds, .mir_type = callee->params[ai].type };
                    DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                    nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = pre_args[ai].sym; nd->sort = ds;
                    if (pre_args[ai].is_scalar_arr) {
                        nd->arr_elems = vir_clone_elems(arena, &pre_args[ai]);
                        nd->arr_len = pre_args[ai].array_len;
                    }
                    if (pre_args[ai].is_slice && !pre_args[ai].is_stride && pre_args[ai].slice_base &&
                        strcmp(pre_args[ai].slice_base, "(_ bv0 64)") != 0)
                        nd->arr_base_off = pre_args[ai].slice_base;
                    cs[csc++] = (DxSubst){ .name = callee->params[ai].name, .expr = nd };
                    if ((pre_args[ai].is_slice || pre_args[ai].is_vec) && pre_args[ai].slice_len) {
                        DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                        DxNode *lnd = arena_alloc(arena, sizeof(*lnd)); memset(lnd, 0, sizeof(*lnd));
                        lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = pre_args[ai].slice_len; lnd->sort = ls;
                        cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "%s__len", callee->params[ai].name), .expr = lnd };
                    }
                    if (pre_args[ai].is_struct && pre_args[ai].st) {
                        uint32_t lcur = 0;
                        vir_struct_bind_leaves(arena, mod, pre_args[ai].st, callee->params[ai].name,
                                               &pre_args[ai], &lcur, mode == VIR_ARITH_MATH_INT, cs, &csc);
                        if (callee->params[ai].mode != MIR_MODE_OUT && vir_struct_has_inv(pre_args[ai].st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, pre_args[ai].st, &pre_args[ai], mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred)
                                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                       in->line, in->col, VIR_OB_STRUCT_INV, pre_args[ai].st->name, pc,
                                       entry_vals, vals, ipred, pc_assume);
                        }
                    }
                    if (callee->params[ai].mode != MIR_MODE_OUT && callee->params[ai].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name,
                                                &pre_args[ai], mode, &rpred, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                               pre_args[ai].width, pre_args[ai].is_signed, in->line, in->col,
                               VIR_OB_REFINEMENT, callee->params[ai].refinement_name, pc,
                               entry_vals, vals, rpred, pc_assume);
                    }
                }
                const char *call_sig = callee->requires_expr && callee->requires_expr[0]
                    ? vir_fmt(arena, "callee=%s,argc=%u,@requires(%s)", callee->name, callee->param_count, callee->requires_expr)
                    : vir_fmt(arena, "callee=%s,argc=%u", callee->name, callee->param_count);
                if (callee->requires_expr && callee->requires_expr[0]) {
                    DxNode *rn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->requires_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &rn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, call_sig, pc, entry_vals, vals,
                           vir_dx_to_str(arena, rn, cs, csc), pc_assume);
                }
                int is_rec = (!is_ghost_proof && vir_is_recursive_edge(mod, fn, callee));
                int rec_ok = 1;
                if (is_rec) {
                    if (!fn_entry_dec_parts || !callee->decreases_expr || !callee->decreases_expr[0]) {
                        rec_ok = 0;
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: recursive call to '%s' in '%s' requires @decreases(...)", callee->name, fn->name);
                        return 0;
                    }
                    const char **cparts = NULL;
                    uint32_t ccnt = 0;
                    if (!vir_split_top_level_commas(arena, callee->decreases_expr, &cparts, &ccnt) ||
                        ccnt != fn_entry_dec_count) {
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: recursive @decreases arity mismatch calling '%s' from '%s'", callee->name, fn->name);
                        return 0;
                    }
                    const char **np = arena_alloc(arena, sizeof(*np) * ccnt);
                    for (uint32_t mi = 0; mi < ccnt; ++mi) {
                        DxNode *cdn = NULL; int esc = 0;
                        if (!dx_parse_and_check(arena, mod, cparts[mi], cv, cvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &cdn, NULL, &esc, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        np[mi] = vir_dx_to_measure_str(arena, mode, cdn, cs, csc);
                    }
                    const char *term_pred = vir_lex_term_pred(arena, mode, fn_entry_dec_parts, np, ccnt);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_TERMINATION, call_sig, pc, entry_vals, vals,
                           term_pred, pc_assume);
                }
                const char *ret_sym = NULL;
                int ret_dx_ok = 0;
                if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const MirType *dty = fn->locals[in->dst_local].type;
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0; uint64_t ral = 0;
                    const MirStruct *rst = NULL;
                    const MirEnum *ren = NULL;
                    if (vir_struct_info(mod, dty, &rst)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        uint32_t nl = vir_struct_leaf_count(mod, rst, 0), cur = 0;
                        VirVal rv_s = { .sym = ret_sym, .is_struct = 1, .st = rst, .st_mod = mod, .valid = 1 };
                        vir_val_alloc_elems(arena, &rv_s, nl);
                        vir_struct_init_leaf_syms(arena, mod, rst, ret_sym, &rv_s, &cur, mode, &decls, 1);
                        vals[in->dst_local] = rv_s;
                        ret_dx_ok = 1;
                        if (vir_struct_has_inv(rst)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, rst, &rv_s, mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred) {
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                                pc_assume |= VIR_ASSUME_STRUCT_INV;
                            }
                        }
                    } else if (vir_array_info(dty, &ral, &w, &sgn, &ib)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        if (ral <= VIR_SCALAR_ARR_MAX) {
                            VirVal av = { .sym = ret_sym, .width = w, .is_signed = sgn, .is_bool = ib,
                                          .is_array = 1, .is_scalar_arr = 1, .array_len = ral, .valid = 1 };
                            vir_val_alloc_elems(arena, &av, (uint32_t)ral);
                            for (uint64_t k = 0; k < ral; ++k) {
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", ret_sym, (unsigned long long)k);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            av.elems[k], vir_sort_str(arena, mode, w, ib)));
                            }
                            vals[in->dst_local] = av;
                        } else {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_arr_sort_str(arena, w, ib)));
                            vals[in->dst_local] = (VirVal){ .sym = ret_sym, .width = w, .is_signed = sgn, .is_bool = ib,
                                                            .is_array = 1, .array_len = ral, .valid = 1 };
                            uses_arrays = 1;
                        }
                        ret_dx_ok = 1;
                    } else if (vir_slice_info(dty, &w, &sgn, &ib) || vir_stride_info(dty, &w, &sgn, &ib) || vir_vec_info(dty, &w, &sgn, &ib)) {
                        int is_v = (dty->kind == MIR_TY_VEC), is_stv = (dty->kind == MIR_TY_STRIDE);
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        const char *lsym = vir_fmt(arena, "%s__len", ret_sym);
                        const char *csym = is_v ? vir_fmt(arena, "%s__cap", ret_sym) : NULL;
                        const char *stps = is_stv ? vir_fmt(arena, "%s__step", ret_sym) : NULL;
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_arr_sort_str(arena, w, ib)));
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", lsym));
                        strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", lsym));
                        if (is_v) {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", csym));
                            strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", csym, lsym));
                        }
                        if (is_stv) {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", stps));
                            strarr_push(&decls, vir_fmt(arena, "(assert (distinct %s (_ bv0 64)))", stps));
                        }
                        vals[in->dst_local] = (VirVal){ .sym = ret_sym, .width = w, .is_signed = sgn, .is_bool = ib,
                                                        .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                                        .slice_len = lsym, .slice_base = "(_ bv0 64)",
                                                        .stride_step = stps, .vec_cap = csym,
                                                        .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                        uses_arrays = 1;
                        ret_dx_ok = !is_stv;
                    } else if (vir_enum_info(mod, dty, &ren)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_sort_str(arena, mode, 64, 0)));
                        vals[in->dst_local] = (VirVal){ .sym = ret_sym, .width = 64, .is_signed = 1, .is_enum = 1, .en = ren, .valid = 1 };
                    } else if (dty && (dty->kind == MIR_TY_RESULT || dty->kind == MIR_TY_OPTION)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        int is_res = (dty->kind == MIR_TY_RESULT), is_opt = (dty->kind == MIR_TY_OPTION);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_sort_str(arena, mode, 64, 0)));
                        strarr_push(&decls, vir_fmt(arena, "(assert (or (= %s %s) (= %s %s)))",
                                                    ret_sym, mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)",
                                                    ret_sym, mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)"));
                        VirVal rv = { .sym = ret_sym, .width = 64, .is_signed = 1,
                                      .is_result = is_res, .is_option = is_opt, .valid = 1 };
                        uint32_t ow = 0, ew = 0; int os = 0, ob = 0, es = 0, eb = 0;
                        const MirEnum *oen = NULL, *een = NULL;
                        if (dty->inner && vir_scalar_info_ex(dty->inner, &ow, &os, &ob, NULL)) {
                            const char *ok_s = vir_fmt(arena, "%s__ok", ret_sym);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ok_s, vir_sort_str(arena, mode, ow, ob)));
                            rv.res_ok = ok_s; rv.ok_w = ow; rv.ok_sgn = os; rv.ok_bool = ob;
                        } else if (dty->inner && vir_enum_info(mod, dty->inner, &oen)) {
                            const char *ok_s = vir_fmt(arena, "%s__ok", ret_sym);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ok_s, vir_sort_str(arena, mode, 64, 0)));
                            VirVal *ov = arena_alloc(arena, sizeof(VirVal));
                            *ov = (VirVal){ .sym = ok_s, .width = 64, .is_signed = 1, .is_enum = 1, .en = oen, .valid = 1 };
                            rv.res_ok = ok_s; rv.ok_w = 64; rv.ok_sgn = 1; rv.ok_val = ov;
                        }
                        if (is_res && dty->error && vir_scalar_info_ex(dty->error, &ew, &es, &eb, NULL)) {
                            const char *er_s = vir_fmt(arena, "%s__err", ret_sym);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", er_s, vir_sort_str(arena, mode, ew, eb)));
                            rv.res_err = er_s; rv.err_w = ew; rv.err_sgn = es; rv.err_bool = eb;
                        } else if (is_res && dty->error && vir_enum_info(mod, dty->error, &een)) {
                            const char *er_s = vir_fmt(arena, "%s__err", ret_sym);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", er_s, vir_sort_str(arena, mode, 64, 0)));
                            VirVal *ev_ = arena_alloc(arena, sizeof(VirVal));
                            *ev_ = (VirVal){ .sym = er_s, .width = 64, .is_signed = 1, .is_enum = 1, .en = een, .valid = 1 };
                            rv.res_err = er_s; rv.err_w = 64; rv.err_sgn = 1; rv.err_val = ev_;
                        }
                        vals[in->dst_local] = rv;
                    } else if (vir_scalar_info_ex(dty, &w, &sgn, &ib, &isf)) {
                        ret_sym = vir_fmt(arena, "_cr%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ret_sym, vir_sort_str(arena, mode, w, ib)));
                        vals[in->dst_local] = (VirVal){ .sym = ret_sym, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                        ret_dx_ok = 1;
                        if (rec_ok && callee && !callee->is_extern && !callee->assurance.is_draft &&
                            callee->ret_refinement) {
                            const char *rpred = NULL;
                            if (!vir_build_ref_pred(arena, mod, callee->ret_refinement, &vals[in->dst_local],
                                                    mode, &rpred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (rpred) {
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, rpred));
                                pc_assume |= VIR_ASSUME_REFINEMENT;
                            }
                        }
                    } else if (vir_is_opaque_local_ty_mod(mod, dty)) {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    } else goto unsupp;
                }
                if (!is_ghost_proof) {
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        const char *hv = vir_fmt(arena, "_chv%u", seq++);
                        DxSort ds;
                        int has_ds = dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds);
                        if (vals[rl].is_scalar_arr) {
                            VirVal av = vals[rl]; av.sym = hv;
                            vir_val_alloc_elems(arena, &av, (uint32_t)av.array_len);
                            for (uint64_t k = 0; k < av.array_len; ++k) {
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                            av.elems[k], vir_sort_str(arena, mode, av.width, av.is_bool)));
                            }
                            vals[rl] = av;
                            if (has_ds) {
                                DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                                nd->arr_elems = vir_clone_elems(arena, &av); nd->arr_len = av.array_len;
                                cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                            }
                            vir_invalidate_slice_deps(vals, lc, rl, rl);
                        } else if (vals[rl].is_array) {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_arr_sort_str(arena, vals[rl].width, vals[rl].is_bool)));
                            vals[rl].sym = hv;
                            if (has_ds) {
                                DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                                if (vals[rl].is_slice && !vals[rl].is_stride && vals[rl].slice_base &&
                                    strcmp(vals[rl].slice_base, "(_ bv0 64)") != 0)
                                    nd->arr_base_off = vals[rl].slice_base;
                                cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                            }
                            vir_invalidate_slice_deps(vals, lc, rl, rl);
                        } else if (vals[rl].is_slice) {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_arr_sort_str(arena, vals[rl].width, vals[rl].is_bool)));
                            if (vals[rl].is_vec) {
                                const char *nl = vir_fmt(arena, "%s__len", hv);
                                const char *nc = vir_fmt(arena, "%s__cap", hv);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", nl));
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", nc));
                                strarr_push(&decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", nl));
                                strarr_push(&decls, vir_fmt(arena, "(assert (bvuge %s %s))", nc, nl));
                                vals[rl].slice_len = nl; vals[rl].vec_cap = nc;
                            }
                            vals[rl].sym = hv;
                            if (has_ds) {
                                DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                                if (vals[rl].is_slice && !vals[rl].is_stride && vals[rl].slice_base &&
                                    strcmp(vals[rl].slice_base, "(_ bv0 64)") != 0)
                                    nd->arr_base_off = vals[rl].slice_base;
                                cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                                DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                                DxNode *lnd = arena_alloc(arena, sizeof(*lnd)); memset(lnd, 0, sizeof(*lnd));
                                lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = vals[rl].slice_len; lnd->sort = ls;
                                cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s__len", callee->params[ai].name), .expr = lnd };
                            }
                            if (vals[rl].slice_src_local != MIR_NO_LOCAL && vals[rl].slice_src_local < lc) {
                                uint32_t bl = vals[rl].slice_src_local;
                                vir_invalidate_slice_deps(vals, lc, bl, rl);
                                if (vals[bl].valid && vals[bl].is_scalar_arr) {
                                    const char *bhv = vir_fmt(arena, "_s%u", seq++);
                                    VirVal nv = vir_val_clone_elems_copy(arena, &vals[bl]);
                                    nv.sym = bhv;
                                    for (uint64_t k = 0; k < nv.array_len; ++k) {
                                        nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                                    nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                                    }
                                    vals[bl] = nv;
                                } else if (vals[bl].valid && (vals[bl].is_array || vals[bl].is_slice)) {
                                    const char *bhv = vir_fmt(arena, "_s%u", seq++);
                                    strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                                bhv, vir_arr_sort_str(arena, vals[bl].width, vals[bl].is_bool)));
                                    vals[bl].sym = bhv;
                                } else {
                                    memset(&vals[bl], 0, sizeof(vals[bl]));
                                }
                            }
                            vir_invalidate_slice_deps(vals, lc, rl, rl);
                        } else if (vals[rl].is_struct && vals[rl].st) {
                            uint32_t nl = vir_struct_leaf_count(mod, vals[rl].st, 0), cur = 0, bcur = 0;
                            VirVal sv = vals[rl]; sv.sym = hv; sv.st_mod = mod;
                            vir_val_alloc_elems(arena, &sv, nl);
                            vir_struct_init_leaf_syms(arena, mod, sv.st, hv, &sv, &cur, mode, &decls, 1);
                            vir_struct_bind_leaves(arena, mod, sv.st, vir_fmt(arena, "post_%s", callee->params[ai].name),
                                                   &sv, &bcur, mode == VIR_ARITH_MATH_INT, cs, &csc);
                            vals[rl] = sv;
                            if (vir_struct_has_inv(sv.st)) {
                                const char *ipred = NULL;
                                if (!vir_build_struct_inv_pred(arena, mod, sv.st, &sv, mode, &ipred, err_buf, err_cap)) {
                                    free(decls.items); free(obs.items); return 0;
                                }
                                if (ipred) {
                                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                                    pc_assume |= VIR_ASSUME_STRUCT_INV;
                                }
                            }
                        } else if (vals[rl].is_enum || vals[rl].is_result || vals[rl].is_option) {
                            memset(&vals[rl], 0, sizeof(vals[rl]));
                        } else {
                            uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                            vir_scalar_info_ex(fn->locals[rl].type, &w, &sgn, &ib, &isf);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, w, ib)));
                            vals[rl] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                            if (rec_ok && !callee->is_extern && !callee->assurance.is_draft &&
                                callee->params[ai].refinement_name) {
                                const char *rpred = NULL;
                                if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name, &vals[rl],
                                                        mode, &rpred, err_buf, err_cap)) {
                                    free(decls.items); free(obs.items); return 0;
                                }
                                if (rpred) {
                                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, rpred));
                                    pc_assume |= VIR_ASSUME_REFINEMENT;
                                }
                            }
                            if (has_ds) {
                                DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                                nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = hv; nd->sort = ds;
                                if (vals[rl].is_slice && !vals[rl].is_stride && vals[rl].slice_base &&
                                    strcmp(vals[rl].slice_base, "(_ bv0 64)") != 0)
                                    nd->arr_base_off = vals[rl].slice_base;
                                cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "post_%s", callee->params[ai].name), .expr = nd };
                            }
                        }
                    }
                }
                if (rec_ok && callee->ensures_expr && callee->ensures_expr[0]) {
                    if (ret_sym && ret_dx_ok && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        DxSort rs;
                        dx_sort_from_mir_type(callee->ret_type, mode == VIR_ARITH_MATH_INT, &rs);
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        cv[cvc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                        cs[csc++] = (DxSubst){ .name = "return", .expr = nd };
                        if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                            const VirVal *rv_p = &vals[in->dst_local];
                            if (rv_p->is_struct && rv_p->st) {
                                if (!cp_has_ret) {
                                    uint32_t c1 = 0;
                                    vir_struct_bind_leaves(arena, mod, rv_p->st, "ret", rv_p, &c1, mode == VIR_ARITH_MATH_INT, cs, &csc);
                                }
                                uint32_t c2 = 0;
                                vir_struct_bind_leaves(arena, mod, rv_p->st, "return", rv_p, &c2, mode == VIR_ARITH_MATH_INT, cs, &csc);
                            } else if ((rv_p->is_slice || rv_p->is_vec) && rv_p->slice_len) {
                                DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                                DxNode *lnd = arena_alloc(arena, sizeof(*lnd)); memset(lnd, 0, sizeof(*lnd));
                                lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = rv_p->slice_len; lnd->sort = ls;
                                if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret__len", .expr = lnd };
                                cs[csc++] = (DxSubst){ .name = "return__len", .expr = lnd };
                            }
                        }
                    }
                    DxNode *en = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->ensures_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &en, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, vir_dx_to_str(arena, en, cs, csc)));
                    pc_assume |= VIR_ASSUME_CALLEE_ENSURES;
                }
                if (rec_ok && callee->ensures_ok_expr && callee->ensures_ok_expr[0] &&
                    !wkyvir_mir_func_may_fault(callee)) {
                    if (!callee->ensures_expr && ret_sym && ret_dx_ok && callee->ret_type && callee->ret_type->kind != MIR_TY_VOID) {
                        DxSort rs;
                        dx_sort_from_mir_type(callee->ret_type, mode == VIR_ARITH_MATH_INT, &rs);
                        int cp_has_ret = 0;
                        for (uint32_t pi2 = 0; pi2 < callee->param_count; ++pi2)
                            if (callee->params[pi2].name && !strcmp(callee->params[pi2].name, "ret")) cp_has_ret = 1;
                        if (!cp_has_ret) cv[cvc++] = (DxVar){ .name = "ret", .sort = rs, .mir_type = callee->ret_type };
                        cv[cvc++] = (DxVar){ .name = "return", .sort = rs, .mir_type = callee->ret_type };
                        DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                        nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = ret_sym; nd->sort = rs;
                        if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret", .expr = nd };
                        cs[csc++] = (DxSubst){ .name = "return", .expr = nd };
                        if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                            const VirVal *rv_p = &vals[in->dst_local];
                            if (rv_p->is_struct && rv_p->st) {
                                if (!cp_has_ret) {
                                    uint32_t c1 = 0;
                                    vir_struct_bind_leaves(arena, mod, rv_p->st, "ret", rv_p, &c1, mode == VIR_ARITH_MATH_INT, cs, &csc);
                                }
                                uint32_t c2 = 0;
                                vir_struct_bind_leaves(arena, mod, rv_p->st, "return", rv_p, &c2, mode == VIR_ARITH_MATH_INT, cs, &csc);
                            } else if ((rv_p->is_slice || rv_p->is_vec) && rv_p->slice_len) {
                                DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                                DxNode *lnd = arena_alloc(arena, sizeof(*lnd)); memset(lnd, 0, sizeof(*lnd));
                                lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = rv_p->slice_len; lnd->sort = ls;
                                if (!cp_has_ret) cs[csc++] = (DxSubst){ .name = "ret__len", .expr = lnd };
                                cs[csc++] = (DxSubst){ .name = "return__len", .expr = lnd };
                            }
                        }
                    }
                    DxNode *okn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->ensures_ok_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &okn, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, vir_dx_to_str(arena, okn, cs, csc)));
                    pc_assume |= VIR_ASSUME_CALLEE_ENSURES;
                }
                break;
            }

            case MIR_OP_GHOST:
            case MIR_OP_END_LOAN:
                if (in->op == MIR_OP_END_LOAN && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    mut_loan[in->dst_local] = 0;
                break;
            case MIR_OP_ORIGIN_JOIN:
            case MIR_OP_LINEARIZE:
            case MIR_OP_ASSERT:
            case MIR_OP_ASSUME:
                break;

            case MIR_OP_CONST_STR: {
                if (in->dst_local >= lc) goto unsupp;
                const char *as = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", as, vir_arr_sort_str(arena, 8, 0)));
                if (in->str_imm && in->str_len <= 64u) {
                    for (size_t k = 0; k < in->str_len; ++k)
                        strarr_push(&decls, vir_fmt(arena, "(assert (= (select %s (_ bv%zu 64)) (_ bv%u 8)))",
                                                    as, k, (unsigned)(unsigned char)in->str_imm[k]));
                }
                uses_arrays = 1;
                vals[in->dst_local] = (VirVal){ .sym = as, .width = 8, .is_signed = 0, .is_bool = 0,
                                                .is_slice = 1, .slice_len = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)in->str_len),
                                                .slice_base = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                break;
            }

            case MIR_OP_SIZEOF: {
                if (in->dst_local >= lc) goto unsupp;
                uint32_t w = 64; int sgn = 0, ib = 0;
                vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL);
                const char *ss = vir_fmt(arena, "_s%u", seq++);
                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ss, vir_sort_str(arena, mode, w ? w : 64, ib)));
                vals[in->dst_local] = (VirVal){ .sym = ss, .width = w ? w : 64, .is_signed = sgn, .is_bool = ib, .valid = 1 };
                break;
            }

            case MIR_OP_FAULT_CREATE:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                break;

            case MIR_OP_FREE:
                vir_havoc_globals(arena, fn, vals, lc, mode, &seq, &aseq, &decls, &uses_arrays);
                break;

            case MIR_OP_DROP:
                if (in->has_src_path &&
                    mir_type_has_impure_destructor(mod, mir_resolve_path_type(mod, fn, &in->src_path))) {
                    vir_havoc_globals(arena, fn, vals, lc, mode, &seq, &aseq, &decls, &uses_arrays);
                }
                break;

            case MIR_OP_LOCK_ACQUIRE:
            case MIR_OP_LOCK_RELEASE:
            case MIR_OP_ATOMIC_LOAD:
            case MIR_OP_ATOMIC_STORE:
            case MIR_OP_ATOMIC_CAS:
            case MIR_OP_ATOMIC_RMW:
            case MIR_OP_ATOMIC_FENCE:
            case MIR_OP_ATOMIC_WAIT:
            case MIR_OP_ATOMIC_NOTIFY:
            case MIR_OP_SEND:
            case MIR_OP_CHAN_RECV:
            case MIR_OP_CANCEL_CHECK:
            case MIR_OP_REQUEST_CANCEL:
            case MIR_OP_TASK_SPAWN:
            case MIR_OP_TASK_SCOPE_JOIN: {
                if (in->op == MIR_OP_LOCK_RELEASE) {
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                        uint32_t lid = fn->params[pi].local_id;
                        if (lid < lc && vals[lid].is_struct && vir_struct_has_inv(vals[lid].st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, vals[lid].st, &vals[lid], mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred)
                                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii + 300u + pi, in->op, MIR_BIN_ADD,
                                           0, 0, in->line, in->col, VIR_OB_STRUCT_INV, vals[lid].st->name,
                                           pc, entry_vals, vals, ipred, pc_assume);
                        }
                    }
                }
                for (uint32_t li = 0; li < lc; ++li) {
                    int is_mut_p = 0;
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        if (fn->params[pi].local_id == li &&
                            (fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT)) {
                            is_mut_p = 1; break;
                        }
                    }
                    if (!is_mut_p && !fn->locals[li].is_global) continue;
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    const MirStruct *st = NULL;
                    if (vir_struct_info(mod, fn->locals[li].type, &st)) {
                        const char *hv = vir_fmt(arena, "_shv%u", seq++);
                        uint32_t nl = vir_struct_leaf_count(mod, st, 0), cur = 0;
                        VirVal sv = { .sym = hv, .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
                        vir_val_alloc_elems(arena, &sv, nl);
                        vir_struct_init_leaf_syms(arena, mod, st, hv, &sv, &cur, mode, &decls, 1);
                        vals[li] = sv;
                        if (vir_struct_has_inv(st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, st, &sv, mode, &ipred, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            if (ipred) {
                                strarr_push(&decls, vir_fmt(arena, "(assert (=> %s %s))", pc, ipred));
                                pc_assume |= VIR_ASSUME_STRUCT_INV;
                            }
                        }
                    } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf)) {
                        const char *hv = vir_fmt(arena, "_shv%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, w, ib)));
                        vals[li] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&vals[li], 0, sizeof(vals[li]));
                        vir_invalidate_slice_deps(vals, lc, li, li);
                    }
                }
                if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out && in->has_src_path &&
                    in->src_path.root_local < lc) {
                    uint32_t elid = in->src_path.root_local;
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[elid].type, &w, &sgn, &ib, &isf)) {
                        const char *ehv = vir_fmt(arena, "_casexp%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", ehv, vir_sort_str(arena, mode, w, ib)));
                        vals[elid] = (VirVal){ .sym = ehv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&vals[elid], 0, sizeof(vals[elid]));
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf)) {
                        const char *hv = vir_fmt(arena, "_sync%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", hv, vir_sort_str(arena, mode, w, ib)));
                        vals[in->dst_local] = (VirVal){ .sym = hv, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    }
                }
                break;
            }

            case MIR_OP_TASK_SCOPE_BEGIN:
            case MIR_OP_FREEZE:
            case MIR_OP_SIMD_SPLAT:
            case MIR_OP_SIMD_IOTA:
            case MIR_OP_SIMD_LOAD:
            case MIR_OP_SIMD_MASKED_LOAD:
            case MIR_OP_SIMD_STORE:
            case MIR_OP_SIMD_MASKED_STORE:
            case MIR_OP_SIMD_BINOP:
            case MIR_OP_SIMD_CMP:
            case MIR_OP_SIMD_UNOP:
            case MIR_OP_SIMD_SELECT:
            case MIR_OP_SIMD_WIDE:
            case MIR_OP_SIMD_NARROW:
            case MIR_OP_SIMD_SHUFFLE:
            case MIR_OP_SIMD_TBL:
            case MIR_OP_SIMD_GATHER:
            case MIR_OP_SIMD_SCATTER:
            case MIR_OP_SIMD_REDUCE:
            case MIR_OP_SIMD_UNZIP:
            case MIR_OP_SIMD_TARGET_INTRIN:
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                break;

            case MIR_OP_ALLOC: {
                int is_try = in->callee_name &&
                    (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                                         ? fn->locals[in->dst_local].type : NULL;
                int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                if (check_no_abort && !fn->assurance.is_abort_on_oom && (!is_try || is_rc)) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_REQUIRES,
                               in->callee_name ? in->callee_name : "alloc",
                               pc, entry_vals, vals, "false", pc_assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                break;
            }

            case MIR_OP_FUNC_ADDR:
                if (in->callee_name) {
                    const MirFunc *target = mir_find_func(mod, in->callee_name);
                    int t_has_inv_param = 0;
                    if (target) {
                        for (uint32_t pi = 0; pi < target->param_count; ++pi) {
                            if (target->params[pi].mode != MIR_MODE_OUT &&
                                mir_type_has_inv(mod, target->params[pi].type)) {
                                t_has_inv_param = 1; break;
                            }
                        }
                    }
                    if (target && !target->is_extern &&
                        (target->requires_expr || t_has_inv_param) &&
                        !vir_func_requires_is_runtime_evaluable(arena, mod, target)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                   in->line, in->col, VIR_OB_REQUIRES, target->name,
                                   pc, entry_vals, vals, "false", pc_assume);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                break;

            case MIR_OP_BOX_LAMBDA_NEW: {
                if (in->int_imm > 0 && check_no_abort && !fn->assurance.is_fallible_alloc && !fn->assurance.is_abort_on_oom) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_REQUIRES, "box_lambda_alloc",
                               pc, entry_vals, vals, "false", pc_assume);
                }
                if (in->has_src_path && in->src_path.root_local < lc) {
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    if (st && st->kind == MIR_TY_STRUCT) {
                        const MirStruct *ls = mir_find_struct(mod, st->name);
                        if (ls && ls->lambda_has_mut_borrow)
                            vir_invalidate_slice_deps(vals, lc, UINT32_MAX, MIR_NO_LOCAL);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                break;
            }

            case MIR_OP_FIELD_MOVE:
                if (in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type)) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                   in->line, in->col, VIR_OB_STRUCT_INV, "field_move",
                                   pc, entry_vals, vals, "false", pc_assume);
                    }
                    memset(&vals[rl], 0, sizeof(vals[rl]));
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    mut_loan[in->dst_local] = 0;
                }
                break;

            case MIR_OP_LOAN_READ:
            case MIR_OP_SUBVIEW: {
                int is_mut_subview = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                                      in->op == MIR_OP_SUBVIEW &&
                                      fn->locals[in->dst_local].type &&
                                      fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT);
                if (!is_mut_subview) {
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        if (in->has_src_path && in->src_path.proj_count == 0 &&
                            in->src_path.root_local < lc && vals[in->src_path.root_local].valid) {
                            vals[in->dst_local] = vir_val_clone_elems_copy(arena, &vals[in->src_path.root_local]);
                            if (vals[in->dst_local].is_slice || vals[in->dst_local].is_array) {
                                const VirVal *sv_lr = &vals[in->src_path.root_local];
                                vals[in->dst_local].slice_src_local =
                                    (sv_lr->is_slice && sv_lr->slice_src_local != MIR_NO_LOCAL && sv_lr->slice_src_local < lc)
                                        ? sv_lr->slice_src_local : in->src_path.root_local;
                            }
                        } else {
                            memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        }
                        mut_loan[in->dst_local] = 0;
                    }
                    break;
                }
                /* Fall through to mutable loan handling. */
            }
            /* fallthrough */
            case MIR_OP_LOAN_MUT: {
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, "loan_mut_origin",
                               pc, entry_vals, vals, "false", pc_assume);
                    for (uint32_t li = 0; li < lc; ++li) memset(&vals[li], 0, sizeof(vals[li]));
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                   in->line, in->col, VIR_OB_STRUCT_INV, "loan_mut_alias",
                                   pc, entry_vals, vals, "false", pc_assume);
                    }
                    const char *mlen = (vals[rl].valid && vals[rl].is_slice) ? vals[rl].slice_len
                        : (vals[rl].valid && vals[rl].is_array
                           ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)vals[rl].array_len) : NULL);
                    if (vals[rl].valid && vals[rl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[rl]);
                        nv.sym = hv;
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                        }
                        vals[rl] = nv;
                    } else if (vals[rl].valid && vals[rl].is_array) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    hv, vir_arr_sort_str(arena, vals[rl].width, vals[rl].is_bool)));
                        vals[rl].sym = hv;
                    } else {
                        memset(&vals[rl], 0, sizeof(vals[rl]));
                    }
                    vir_invalidate_slice_deps(vals, lc, rl, in->dst_local);
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        if (mlen && fn->locals[in->dst_local].type &&
                            fn->locals[in->dst_local].type->kind == MIR_TY_VIEW_SLICE) {
                            uint32_t ew = 0; int es = 0, eb = 0;
                            if (vir_slice_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) {
                                const char *as = vir_fmt(arena, "_s%u", seq++);
                                strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", as, vir_arr_sort_str(arena, ew, eb)));
                                uses_arrays = 1;
                                vals[in->dst_local] = (VirVal){ .sym = as, .width = ew, .is_signed = es, .is_bool = eb,
                                                                .is_slice = 1, .slice_len = mlen,
                                                                .slice_base = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                            }
                        }
                        mut_loan[in->dst_local] = 1;
                    }
                    break;
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    mut_loan[in->dst_local] = 1;
                }
                break;
            }

            case MIR_OP_MUT_PAIR: {
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, "mut_pair_origin",
                               pc, entry_vals, vals, "false", pc_assume);
                    for (uint32_t li = 0; li < lc; ++li) memset(&vals[li], 0, sizeof(vals[li]));
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                   in->line, in->col, VIR_OB_STRUCT_INV, "mut_pair_alias",
                                   pc, entry_vals, vals, "false", pc_assume);
                    }
                    if (vals[rl].valid && vals[rl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal nv = vir_val_clone_elems_copy(arena, &vals[rl]);
                        nv.sym = hv;
                        for (uint64_t k = 0; k < nv.array_len; ++k) {
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
                        }
                        vals[rl] = nv;
                    } else if (vals[rl].valid && vals[rl].is_array) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    hv, vir_arr_sort_str(arena, vals[rl].width, vals[rl].is_bool)));
                        vals[rl].sym = hv;
                    } else {
                        memset(&vals[rl], 0, sizeof(vals[rl]));
                    }
                    vir_invalidate_slice_deps(vals, lc, rl, in->dst_local);
                }
                if (check_no_abort && in->has_src2_path) {
                    uint32_t il = in->src2_path.root_local, jl = (uint32_t)in->int_imm;
                    const char *pred = "false";
                    if (il < lc && jl < lc && vals[il].valid && vals[jl].valid) {
                        const char *js = vir_bv_coerce(arena, &vals[jl], vals[il].width, vals[il].is_bool);
                        if (js) pred = vir_fmt(arena, "(distinct %s %s)", vals[il].sym, js);
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "mut_pair_disjoint",
                               pc, entry_vals, vals, pred, pc_assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    mut_loan[in->dst_local] = 1;
                }
                break;
            }

            case MIR_OP_RANGE_GUARD: {
                const char *test = "false";
                if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                    vals[in->src_path.root_local].valid) {
                    VirVal sv = vals[in->src_path.root_local];
                    if (in->int_imm & MIR_SLICE_UTF8) {
                        const char *len = sv.is_slice ? sv.slice_len
                            : (sv.is_array ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len) : NULL);
                        const char *idx = in->has_src2_path ? vir_slice_endpoint64(arena, vals, lc, &in->src2_path) : NULL;
                        const char *bytes = (sv.is_slice && sv.width == 8 && !sv.is_bool) ? sv.sym : NULL;
                        test = (len && idx) ? vir_utf8_boundary_pred(arena, bytes, idx, len) : "false";
                    } else if (sv.is_bool) {
                        test = sv.sym;
                    }
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 1, 0,
                           in->line, in->col, VIR_OB_BOUNDS, "range_guard",
                           pc, entry_vals, vals, test, pc_assume);
                break;
            }

            case MIR_OP_SLICE_SPLIT: {
                unsigned flags = (unsigned)in->int_imm;
                int optional = (flags & MIR_SLICE_OPTION) != 0;
                int tuple_out = optional || (flags & MIR_SLICE_TUPLE) != 0;
                const char *base = NULL, *arr_s = NULL, *src_base = "(_ bv0 64)";
                uint32_t ew = 8; int es = 0, eb = 0;
                int exact_bounds = 1;
                if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                    vals[in->src_path.root_local].valid) {
                    VirVal sv = vals[in->src_path.root_local];
                    if (sv.is_slice && !sv.is_opaque_elem) {
                        base = sv.slice_len; arr_s = sv.sym; src_base = sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                        ew = sv.width; es = sv.is_signed; eb = sv.is_bool;
                    } else if (sv.is_array) {
                        base = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                        arr_s = sv.is_scalar_arr
                            ? vir_materialize_scalar_arr(arena, &sv, &seq, &aseq, &decls, &uses_arrays)
                            : sv.sym;
                        ew = sv.width; es = sv.is_signed; eb = sv.is_bool;
                    }
                }
                const char *offset = in->has_src2_path ? vir_slice_endpoint64(arena, vals, lc, &in->src2_path) : NULL;
                const char *point = NULL, *rest = NULL, *bounds = "false";
                if (base && offset) {
                    point = (flags & MIR_SLICE_START_FROM_END)
                        ? vir_fmt(arena, "(bvsub %s %s)", base, offset) : offset;
                    rest = vir_fmt(arena, "(bvsub %s %s)", base, point);
                    bounds = vir_fmt(arena, "(bvule %s %s)", offset, base);
                    if (flags & MIR_SLICE_UTF8) {
                        const char *bytes = (ew == 8 && !eb) ? arr_s : NULL;
                        exact_bounds = (bytes != NULL);
                        bounds = vir_fmt(arena, "(and %s %s)", bounds, vir_utf8_boundary_pred(arena, bytes, point, base));
                    }
                }
                if (!optional) {
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "slice_split",
                               pc, entry_vals, vals, bounds, pc_assume);
                }
                const MirType *dty = in->dst_local < lc ? fn->locals[in->dst_local].type : NULL;
                const MirType *pair_ty = optional && dty && dty->kind == MIR_TY_OPTION ? dty->inner : dty;
                const MirStruct *pst = tuple_out && pair_ty && pair_ty->kind == MIR_TY_STRUCT
                    ? mir_find_struct(mod, pair_ty->name) : NULL;
                const MirType *vty = pst && pst->field_count == 2 ? pst->fields[0].type : dty;
                int is_mut_split = vty && (vty->kind == MIR_TY_VIEW_SLICE || vty->kind == MIR_TY_STRIDE ||
                                           vty->kind == MIR_TY_VIEW_REF) && vty->access == MIR_ORIGIN_MUT;
                if (is_mut_split && in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t srl = in->src_path.root_local;
                    if (vals[srl].valid && vals[srl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal bnv = vir_val_clone_elems_copy(arena, &vals[srl]);
                        bnv.sym = hv;
                        for (uint64_t k = 0; k < bnv.array_len; ++k) {
                            bnv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                        bnv.elems[k], vir_sort_str(arena, mode, bnv.width, bnv.is_bool)));
                        }
                        vals[srl] = bnv;
                    } else if (vals[srl].valid && (vals[srl].is_array || vals[srl].is_slice) && !vals[srl].is_opaque_elem) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)",
                                                    hv, vir_arr_sort_str(arena, vals[srl].width, vals[srl].is_bool)));
                        vals[srl].sym = hv;
                        uses_arrays = 1;
                    } else {
                        memset(&vals[srl], 0, sizeof(vals[srl]));
                    }
                    vir_invalidate_slice_deps(vals, lc, srl, MIR_NO_LOCAL);
                }
                if (optional) {
                    if (in->dst_local < lc) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        if (exact_bounds && point && rest)
                            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () (_ BitVec 64) (ite %s (_ bv1 64) (_ bv0 64)))", tag, bounds));
                        else {
                            strarr_push(&decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", tag));
                            strarr_push(&decls, vir_fmt(arena, "(assert (or (= %s (_ bv0 64)) (= %s (_ bv1 64))))", tag, tag));
                        }
                        VirVal ov = { .sym = tag, .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
                        if (tuple_out && pst && arr_s && point && rest) {
                            const char *r_base = strcmp(src_base, "(_ bv0 64)") != 0
                                ? vir_fmt(arena, "(bvadd %s %s)", src_base, point) : point;
                            VirVal p0 = { .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                          .is_slice = 1, .slice_len = point, .slice_base = src_base,
                                          .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                          .valid = 1 };
                            VirVal p1 = { .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                          .is_slice = 1, .slice_len = rest, .slice_base = r_base,
                                          .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                          .valid = 1 };
                            VirVal *tv = arena_alloc(arena, sizeof(VirVal));
                            *tv = (VirVal){ .sym = vir_fmt(arena, "_sp%u", seq++),
                                            .is_struct = 1, .st = pst, .st_mod = mod, .valid = 1 };
                            vir_val_alloc_elems(arena, tv, 2);
                            vir_val_set_sub_val(arena, tv, 0, &p0);
                            vir_val_set_sub_val(arena, tv, 1, &p1);
                            ov.ok_val = tv;
                        }
                        vals[in->dst_local] = ov;
                    }
                } else if (tuple_out) {
                    if (in->dst_local < lc) {
                        if (pst && arr_s && point && rest) {
                            const char *r_base = strcmp(src_base, "(_ bv0 64)") != 0
                                ? vir_fmt(arena, "(bvadd %s %s)", src_base, point) : point;
                            VirVal p0 = { .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                          .is_slice = 1, .slice_len = point, .slice_base = src_base,
                                          .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                          .valid = 1 };
                            VirVal p1 = { .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                          .is_slice = 1, .slice_len = rest, .slice_base = r_base,
                                          .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                          .valid = 1 };
                            VirVal tv = { .sym = vir_fmt(arena, "_sp%u", seq++),
                                          .is_struct = 1, .st = pst, .st_mod = mod, .valid = 1 };
                            vir_val_alloc_elems(arena, &tv, 2);
                            vir_val_set_sub_val(arena, &tv, 0, &p0);
                            vir_val_set_sub_val(arena, &tv, 1, &p1);
                            vals[in->dst_local] = tv;
                        } else {
                            memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                        }
                    }
                } else {
                    const char *r_base = (arr_s && point)
                        ? (strcmp(src_base, "(_ bv0 64)") != 0 ? vir_fmt(arena, "(bvadd %s %s)", src_base, point) : point)
                        : NULL;
                    if (in->dst_local < lc) {
                        if (arr_s && point)
                            vals[in->dst_local] = (VirVal){ .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                                            .is_slice = 1, .slice_len = point, .slice_base = src_base,
                                                            .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                                            .valid = 1 };
                        else
                            memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    }
                    if (in->has_dst_path && in->dst_path.root_local < lc) {
                        if (arr_s && rest && r_base)
                            vals[in->dst_path.root_local] = (VirVal){ .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                                                      .is_slice = 1, .slice_len = rest, .slice_base = r_base,
                                                                      .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                                                      .valid = 1 };
                        else
                            memset(&vals[in->dst_path.root_local], 0, sizeof(vals[in->dst_path.root_local]));
                    }
                }
                break;
            }

            case MIR_OP_INTRINSIC: {
                if (in->callee_name &&
                    (!strcmp(in->callee_name, "min") || !strcmp(in->callee_name, "max")) &&
                    in->arg_count >= 1) {
                    uint32_t sl = in->args[0].path.root_local;
                    const char *slen = (sl < lc && vals[sl].valid && vals[sl].is_slice) ? vals[sl].slice_len
                        : ((sl < lc && vals[sl].valid && vals[sl].is_array)
                           ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)vals[sl].array_len) : NULL);
                    const char *non_empty = slen ? vir_fmt(arena, "(bvugt %s (_ bv0 64))", slen) : "false";
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "intrinsic_minmax_nonempty",
                               pc, entry_vals, vals, non_empty, pc_assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf)) {
                        const char *un = vir_fmt(arena, "_u%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", un, vir_sort_str(arena, mode, w, ib)));
                        vals[in->dst_local] = (VirVal){ .sym = un, .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    }
                }
                break;
            }

            case MIR_OP_CALL_INDIRECT:
            case MIR_OP_BOX_LAMBDA_CALL:
                if (check_no_abort || fn->assurance.is_total || mod->verify_all) {
                    snprintf(err_buf, err_cap,
                             "vir: indirect/boxed-lambda call in '%s' bb%u:i%u is unverified (use --emit-lean-model for defunctionalized proof)",
                             fn->name, bi, ii);
                    free(decls.items); free(obs.items);
                    return 0;
                }
                for (uint32_t li = 0; li < lc; ++li)
                    if (fn->locals[li].is_global) memset(&vals[li], 0, sizeof(vals[li]));
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                        in->args[ai].path.root_local < lc) {
                        memset(&vals[in->args[ai].path.root_local], 0, sizeof(vals[in->args[ai].path.root_local]));
                        vir_invalidate_slice_deps(vals, lc, in->args[ai].path.root_local, in->args[ai].path.root_local);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf)) {
                        const char *rs = vir_fmt(arena, "_ic%u", seq++);
                        strarr_push(&decls, vir_fmt(arena, "(declare-const %s %s)", rs, vir_sort_str(arena, mode, w, ib)));
                        vals[in->dst_local] = (VirVal){ .sym = rs, .width = w, .is_signed = sgn,
                                                        .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&vals[in->dst_local], 0, sizeof(vals[in->dst_local]));
                    }
                }
                break;

            default:
            unsupp:
                snprintf(err_buf, err_cap, "vir: unsupported opcode %d in '%s' bb%u:i%u (line %u)",
                         (int)in->op, fn->name, bi, ii, in->line);
                free(decls.items); free(obs.items);
                return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
            if (has_ret && fn->locals[t->ret_path.root_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local returned from '%s'", fn->name);
                free(decls.items); free(obs.items); return 0;
            }
            if (has_ret && fn->ret_refinement) {
                const char *rpred = NULL;
                if (!vir_build_ref_pred(arena, mod, fn->ret_refinement, &vals[t->ret_path.root_local],
                                        mode, &rpred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 200u, MIR_OP_NOP, MIR_BIN_ADD,
                       vals[t->ret_path.root_local].width, vals[t->ret_path.root_local].is_signed,
                       t->line, t->col, VIR_OB_REFINEMENT, fn->ret_refinement, pc, entry_vals, vals,
                       rpred, pc_assume);
            }
            if (has_ret && vals[t->ret_path.root_local].is_struct && vir_struct_has_inv(vals[t->ret_path.root_local].st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, vals[t->ret_path.root_local].st,
                                               &vals[t->ret_path.root_local], mode, &ipred, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                if (ipred)
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 201u, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[t->ret_path.root_local].st->name,
                           pc, entry_vals, vals, ipred, pc_assume);
            }
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && vals[lid].is_struct && vir_struct_has_inv(vals[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[lid].st, &vals[lid], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[lid].st->name,
                               pc, entry_vals, vals, ipred, pc_assume);
                }
            }
            if (fn->ensures_expr && fn->ensures_expr[0]) {
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                const char *rsym = valid_ret ? vals[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_vals, 0, rsym, valid_ret,
                                        valid_ret ? &vals[t->ret_path.root_local] : NULL, NULL,
                                        post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->ens_ast)
                                  ? fn->ens_ast : NULL;
                int esc_err = 0;
                if (!ens && !dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                                mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                dx_collect_definedness(arena, ens, "v_", es, esc, "true", &edefs, &edcnt);
                for (uint32_t di = 0; di < edcnt; ++di) {
                    VirObKind dk = !strcmp(edefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(edefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, edefs[di].guard_smt);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 100u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "ens_def=%u", di),
                           gpc, entry_vals, vals, edefs[di].smt_pred, pc_assume);
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "ret=%s", rsym) : "ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                       valid_ret ? vals[t->ret_path.root_local].width : 0,
                       valid_ret ? vals[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens, es, esc), pc_assume);
            }
            if (fn->ensures_ok_expr && fn->ensures_ok_expr[0]) {
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                int is_res_r = (valid_ret && vals[t->ret_path.root_local].is_result);
                int provably_err = is_res_r && vals[t->ret_path.root_local].sym &&
                                   (!strcmp(vals[t->ret_path.root_local].sym, "0") ||
                                    !strcmp(vals[t->ret_path.root_local].sym, "(_ bv0 64)"));
                if (is_res_r && !vals[t->ret_path.root_local].res_ok && !provably_err) {
                    free(decls.items); free(obs.items);
                    snprintf(err_buf, err_cap,
                             "vir: merged non-scalar result<T, E> lacks tracked ok payload for @ensures_ok in '%s' (fail-closed)",
                             fn->name);
                    return 0;
                }
                if (provably_err && !vals[t->ret_path.root_local].res_ok) {
                    /* Guaranteed err(...) return; skip @ensures_ok. */
                } else {
                    const char *rsym = is_res_r ? vals[t->ret_path.root_local].res_ok
                                                : (valid_ret ? vals[t->ret_path.root_local].sym : NULL);
                    const char *use_pc = is_res_r
                        ? vir_fmt(arena, "(and %s (= %s %s))", pc, vals[t->ret_path.root_local].sym,
                                  mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)")
                        : pc;
                    const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        post_syms[pi] = NULL;
                        if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                            fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                            post_syms[pi] = vals[fn->params[pi].local_id].sym;
                    }
                    DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                    const VirVal *rval_p = is_res_r ? vals[t->ret_path.root_local].ok_val
                                                    : (valid_ret ? &vals[t->ret_path.root_local] : NULL);
                    build_env_subst_res_val(arena, fn, entry_vals, 0, rsym, valid_ret, rval_p, NULL,
                                            post_syms, vals, mode, &ev, &evc, &es, &esc);
                    DxNode *ens_ok = NULL; int esc_err = 0;
                    if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    DxDefinedOb *okdefs = NULL; uint32_t okdc = 0;
                    dx_collect_definedness(arena, ens_ok, "v_", es, esc, "true", &okdefs, &okdc);
                    for (uint32_t di = 0; di < okdc; ++di) {
                        VirObKind dk = !strcmp(okdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                     : (!strcmp(okdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                        const char *gpc = (!strcmp(okdefs[di].guard_smt, "true"))
                                              ? use_pc : vir_fmt(arena, "(and %s %s)", use_pc, okdefs[di].guard_smt);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 120u + di, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, dk, vir_fmt(arena, "ok_def=%u", di),
                               gpc, entry_vals, vals, okdefs[di].smt_pred, pc_assume);
                    }
                    const char *opsig = valid_ret ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void";
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                           is_res_r ? vals[t->ret_path.root_local].ok_w : (valid_ret ? vals[t->ret_path.root_local].width : 0),
                           is_res_r ? vals[t->ret_path.root_local].ok_sgn : (valid_ret ? vals[t->ret_path.root_local].is_signed : 0),
                           t->line, t->col, VIR_OB_ENSURES, opsig, use_pc, entry_vals, vals,
                           vir_dx_to_str(arena, ens_ok, es, esc), pc_assume);
                }
            }
            if (has_ret && vals[t->ret_path.root_local].is_result &&
                vals[t->ret_path.root_local].res_err &&
                fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                VirVal rv = vals[t->ret_path.root_local];
                const char *use_pc = vir_fmt(arena, "(and %s (= %s %s))", pc, rv.sym,
                                             mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)");
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_vals, 0, rv.res_err, 1, rv.err_val,
                                        (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                        post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                DxDefinedOb *erdefs = NULL; uint32_t erdc = 0;
                dx_collect_definedness(arena, ens_err, "v_", es, esc, "true", &erdefs, &erdc);
                for (uint32_t di = 0; di < erdc; ++di) {
                    VirObKind dk = !strcmp(erdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(erdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(erdefs[di].guard_smt, "true"))
                                          ? use_pc : vir_fmt(arena, "(and %s %s)", use_pc, erdefs[di].guard_smt);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 140u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "err_def=%u", di),
                           gpc, entry_vals, vals, erdefs[di].smt_pred, pc_assume);
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 2u, MIR_OP_NOP, MIR_BIN_ADD,
                       rv.err_w, rv.err_sgn, t->line, t->col, VIR_OB_FAULT_ENSURES,
                       vir_fmt(arena, "err_ret=%s", rv.res_err), use_pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_err, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_FAULT_RET) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && vals[lid].is_struct && vir_struct_has_inv(vals[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, vals[lid].st, &vals[lid], mode, &ipred, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    if (ipred)
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, vals[lid].st->name,
                               pc, entry_vals, vals, ipred, pc_assume);
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                uint32_t rb_ii = blk->inst_count + 1000u;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid >= lc || !entry_vals[lid].valid || !vals[lid].valid) {
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: unmodeled rollback param '%s' in '%s'", fn->params[pi].name, fn->name);
                        return 0;
                    }
                    if (vals[lid].is_struct && vals[lid].st) {
                        if (!vir_struct_all_fields_valid(&vals[lid])) {
                            free(decls.items); free(obs.items);
                            snprintf(err_buf, err_cap, "vir: uninitialized field in rollback struct '%s'", fn->params[pi].name);
                            return 0;
                        }
                        for (uint32_t fi = 0; fi < vals[lid].elem_count; ++fi) {
                            const char *rb_fn = (vals[lid].elem_count == vals[lid].st->field_count && vals[lid].st->fields[fi].name)
                                ? vir_fmt(arena, "rollback=%s.%s", fn->params[pi].name, vals[lid].st->fields[fi].name)
                                : vir_fmt(arena, "rollback=%s.leaf%u", fn->params[pi].name, fi);
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   0, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   rb_fn,
                                   pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vir_val_get_elem(&vals[lid], fi), vir_val_get_elem(&entry_vals[lid], fi)), pc_assume);
                        }
                    } else if (vals[lid].is_scalar_arr) {
                        for (uint64_t k = 0; k < vals[lid].array_len; ++k) {
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   vals[lid].width, vals[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s[%llu]", fn->params[pi].name, (unsigned long long)k),
                                   pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vir_val_get_elem(&vals[lid], (uint32_t)k), vir_val_get_elem(&entry_vals[lid], (uint32_t)k)), pc_assume);
                        }
                    } else if (vals[lid].is_slice) {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                               vals[lid].width, vals[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", vals[lid].sym, entry_vals[lid].sym), pc_assume);
                        if (vals[lid].slice_len && entry_vals[lid].slice_len)
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.len", fn->params[pi].name), pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vals[lid].slice_len, entry_vals[lid].slice_len), pc_assume);
                        if (vals[lid].slice_base && entry_vals[lid].slice_base)
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.base", fn->params[pi].name), pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vals[lid].slice_base, entry_vals[lid].slice_base), pc_assume);
                        if (vals[lid].is_vec && vals[lid].vec_cap && entry_vals[lid].vec_cap)
                            add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.cap", fn->params[pi].name), pc, entry_vals, vals,
                                   vir_fmt(arena, "(= %s %s)", vals[lid].vec_cap, entry_vals[lid].vec_cap), pc_assume);
                    } else {
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                               vals[lid].width, vals[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_vals, vals,
                               vir_fmt(arena, "(= %s %s)", vals[lid].sym, entry_vals[lid].sym), pc_assume);
                    }
                }
            }
            if (fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
                int valid_ret = (has_ret && vals[t->ret_path.root_local].valid);
                int is_res_r = (valid_ret && vals[t->ret_path.root_local].is_result);
                const char *rsym = is_res_r ? vals[t->ret_path.root_local].res_err
                                            : (valid_ret ? vals[t->ret_path.root_local].sym : NULL);
                if (is_res_r && !rsym) valid_ret = 0;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && vals[fn->params[pi].local_id].valid)
                        post_syms[pi] = vals[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res(arena, fn, entry_vals, 0, rsym, valid_ret,
                                    (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                    post_syms, vals, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                DxDefinedOb *erdefs = NULL; uint32_t erdc = 0;
                dx_collect_definedness(arena, ens_err, "v_", es, esc, "true", &erdefs, &erdc);
                for (uint32_t di = 0; di < erdc; ++di) {
                    VirObKind dk = !strcmp(erdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(erdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(erdefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, erdefs[di].guard_smt);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 140u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "err_def=%u", di),
                           gpc, entry_vals, vals, erdefs[di].smt_pred, pc_assume);
                }
                const char *opsig = valid_ret ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void";
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count + 50000u, MIR_OP_NOP, MIR_BIN_ADD,
                       is_res_r ? vals[t->ret_path.root_local].err_w : (valid_ret ? vals[t->ret_path.root_local].width : 0),
                       is_res_r ? vals[t->ret_path.root_local].err_sgn : (valid_ret ? vals[t->ret_path.root_local].is_signed : 0),
                       t->line, t->col, VIR_OB_FAULT_ENSURES, opsig, pc, entry_vals, vals,
                       vir_dx_to_str(arena, ens_err, es, esc), pc_assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, t->target);
            if (be_li >= 0) {
                VirLoop *blp = &loops[be_li];
                DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                build_env_subst_loop(arena, fn, vals, blp, mode, &bv, &bvc, &bs, &bsc);
                DxNode *inv_b = NULL; int esc = 0;
                if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &inv_b, NULL, &esc, err_buf, err_cap)) {
                    free(decls.items); free(obs.items); return 0;
                }
                add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, pc,
                       entry_vals, vals, vir_dx_to_str(arena, inv_b, bs, bsc), pc_assume);
                if (blp->dec_checked && blp->dec_expr && blp->entry_dec_parts) {
                    const char **lparts = NULL; uint32_t ldc = 0;
                    if (!vir_split_top_level_commas(arena, blp->dec_expr, &lparts, &ldc) || ldc != blp->entry_dec_count) {
                        free(decls.items); free(obs.items);
                        snprintf(err_buf, err_cap, "vir: loop @decreases arity mismatch in '%s'", fn->name);
                        return 0;
                    }
                    const char **np = arena_alloc(arena, sizeof(*np) * ldc);
                    for (uint32_t mi = 0; mi < ldc; ++mi) {
                        DxNode *dn = NULL;
                        if (!dx_parse_and_check(arena, mod, lparts[mi], bv, bvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                            free(decls.items); free(obs.items); return 0;
                        }
                        np[mi] = vir_dx_to_measure_str_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, dn, bs, bsc);
                    }
                    const char *pred = vir_lex_term_pred_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, blp->entry_dec_parts, np, ldc);
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                           t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, pc,
                           entry_vals, vals, pred, pc_assume);
                }
            } else {
                push_vir_edge(arena, in_edges, in_cnt, in_cap, t->target, bi, pc, pc_assume, lc, vals);
            }
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && vals[t->cond_local].valid && vals[t->cond_local].is_bool) {
            if (fn->locals[t->cond_local].is_ghost) {
                snprintf(err_buf, err_cap, "vir: ghost local controls branch in '%s'", fn->name);
                free(decls.items); free(obs.items); return 0;
            }
            const char *tpc = vir_fmt(arena, "_e%u", seq++);
            const char *epc = vir_fmt(arena, "_e%u", seq++);
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s %s))", tpc, pc, vals[t->cond_local].sym));
            strarr_push(&decls, vir_fmt(arena, "(define-fun %s () Bool (and %s (not %s)))", epc, pc, vals[t->cond_local].sym));
            uint32_t tgts[2] = { t->target, t->else_target };
            const char *conds[2] = { tpc, epc };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, d);
                if (be_li >= 0) {
                    VirLoop *blp = &loops[be_li];
                    DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                    build_env_subst_loop(arena, fn, vals, blp, mode, &bv, &bvc, &bs, &bsc);
                    DxNode *inv_b = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &inv_b, NULL, &esc, err_buf, err_cap)) {
                        free(decls.items); free(obs.items); return 0;
                    }
                    add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                           t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, conds[k],
                           entry_vals, vals, vir_dx_to_str(arena, inv_b, bs, bsc), pc_assume | VIR_ASSUME_BRANCH_COND);
                    if (blp->dec_checked && blp->dec_expr && blp->entry_dec_parts) {
                        const char **lparts = NULL; uint32_t ldc = 0;
                        if (!vir_split_top_level_commas(arena, blp->dec_expr, &lparts, &ldc) || ldc != blp->entry_dec_count) {
                            free(decls.items); free(obs.items);
                            snprintf(err_buf, err_cap, "vir: loop @decreases arity mismatch in '%s'", fn->name);
                            return 0;
                        }
                        const char **np = arena_alloc(arena, sizeof(*np) * ldc);
                        for (uint32_t mi = 0; mi < ldc; ++mi) {
                            DxNode *dn = NULL;
                            if (!dx_parse_and_check(arena, mod, lparts[mi], bv, bvc,
                                                    mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                                free(decls.items); free(obs.items); return 0;
                            }
                            np[mi] = vir_dx_to_measure_str_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, dn, bs, bsc);
                        }
                        const char *pred = vir_lex_term_pred_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, blp->entry_dec_parts, np, ldc);
                        add_ob_lim(arena, &obs, decls.count, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                               t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, conds[k],
                               entry_vals, vals, pred, pc_assume | VIR_ASSUME_BRANCH_COND);
                    }
                } else {
                    push_vir_edge(arena, in_edges, in_cnt, in_cap, d, bi, conds[k],
                                  pc_assume | VIR_ASSUME_BRANCH_COND, lc, vals);
                }
            }
        } else if (t->kind != MIR_TERM_UNREACHABLE) {
            snprintf(err_buf, err_cap, "vir: unsupported terminator %d in '%s' bb%u", (int)t->kind, fn->name, bi);
            free(decls.items); free(obs.items); return 0;
        }
    }

    if (out_vf) {
        memset(out_vf, 0, sizeof(*out_vf));
        out_vf->name = arena_strdup(arena, fn->name);
        out_vf->mode = mode;
        out_vf->uses_arrays = uses_arrays;
        out_vf->has_entry_assumptions = (base_assume != VIR_ASSUME_NONE);
        out_vf->ssa_count = seq;
        memcpy(out_vf->mir_sha256, mir_sha, 65);
        out_vf->decls = arena_alloc(arena, sizeof(const char *) * (decls.count ? decls.count : 1));
        if (decls.count) memcpy(out_vf->decls, decls.items, sizeof(const char *) * decls.count);
        out_vf->decl_count = decls.count;
        out_vf->req_decl_count = req_decl_count;
        out_vf->obs = arena_alloc(arena, sizeof(VirObligation) * (obs.count ? obs.count : 1));
        if (obs.count) memcpy(out_vf->obs, obs.items, sizeof(VirObligation) * obs.count);
        out_vf->ob_count = obs.count;
    }
    free(decls.items); free(obs.items);
    return 1;
}

