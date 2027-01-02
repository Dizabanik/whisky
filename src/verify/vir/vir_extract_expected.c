#include "vir_internal.h"

static void vir_exp_invalidate_slice_deps(VirVal *env, uint32_t lc, uint32_t root_local, uint32_t skip_local) {
    for (uint32_t i = 0; i < lc; ++i) {
        if (i == skip_local) continue;
        if (env[i].is_slice && env[i].slice_src_local != MIR_NO_LOCAL &&
            (root_local == UINT32_MAX || env[i].slice_src_local == root_local)) {
            memset(&env[i], 0, sizeof(env[i]));
        }
    }
}

int vir_extract_expected_obligations(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     VirArithMode mode, VirObligation **expected_out,
                                     uint32_t *count_out, char *err_buf, size_t err_cap) {
    if (!mod || !fn || fn->is_extern || fn->block_count == 0) {
        snprintf(err_buf, err_cap, "vir-indep: invalid function");
        return 0;
    }
    uint32_t lc = fn->local_count, nb = fn->block_count;
    int check_no_abort = vir_func_eff_no_abort(mod, fn);
    for (uint32_t li = 0; li < lc; ++li) {
        uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const MirEnum *en = NULL;
        const MirType *lt = fn->locals[li].type;
        if (fn->locals[li].is_global) {
            if (vir_array_info(lt, &al, &w, &s, &b)) {
                if (mode == VIR_ARITH_MATH_INT) {
                    snprintf(err_buf, err_cap, "vir-indep: array global requires BV"); return 0;
                }
            } else if (!vir_scalar_info_ex(lt, &w, &s, &b, &isf) || isf) {
                snprintf(err_buf, err_cap, "vir-indep: non-scalar global unsupported"); return 0;
            }
            continue;
        }
        if (vir_array_info(lt, &al, &w, &s, &b)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: array requires BV/ABV"); return 0;
            }
        } else if (vir_slice_info(lt, &w, &s, &b) ||
                   vir_stride_info(lt, &w, &s, &b) ||
                   vir_vec_info(lt, &w, &s, &b)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: slice/stride/vec requires BV/ABV"); return 0;
            }
        } else if (vir_opaque_seq_info(lt, NULL)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: slice/vec requires BV/ABV"); return 0;
            }
        } else if (vir_struct_info(mod, lt, &st)) {
            if (mode == VIR_ARITH_MATH_INT) {
                snprintf(err_buf, err_cap, "vir-indep: struct requires BV"); return 0;
            }
        } else if (vir_enum_info(mod, lt, &en)) {
            /* General scalar-payload enum supported. */
        } else if (vir_res_ty_supported(mod, lt, mode)) {
            /* Scalar or non-scalar (struct/array/slice/stride) result<T, E>. */
        } else if (vir_opt_ty_supported(mod, lt, mode)) {
            /* Scalar or non-scalar option<T>. */
        } else if (vir_is_opaque_local_ty_mod(mod, lt)) {
            /* Opaque/invalid unless lowered by a modeled op. */
        } else if (!vir_scalar_info_ex(lt, &w, &s, &b, &isf)) {
            snprintf(err_buf, err_cap, "vir-indep: non-scalar/global local unsupported");
            return 0;
        } else if (isf && mode == VIR_ARITH_MATH_INT) {
            snprintf(err_buf, err_cap, "vir-indep: float requires BV"); return 0;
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
            snprintf(err_buf, err_cap, "vir-indep: max_depth exceeded"); return 0;
        }
        if (!depth_acyclic && (!fn->decreases_expr || !fn->decreases_expr[0] ||
                               strchr(fn->decreases_expr, ',') != NULL ||
                               fn->assurance.max_depth < 2u ||
                               fn->assurance.max_depth > (1ULL << 62))) {
            snprintf(err_buf, err_cap, "vir-indep: recursive max_depth invalid"); return 0;
        }
    }
    VirLoop *loops = NULL; uint32_t lcnt = 0;
    find_vir_loops(arena, fn, &loops, &lcnt);
    for (uint32_t i = 0; i < lcnt; ++i) {
        if (!loops[i].inv_expr || !loops[i].inv_expr[0]) {
            snprintf(err_buf, err_cap, "vir-indep: loop missing @invariant");
            return 0;
        }
    }
    uint32_t *order = arena_alloc(arena, sizeof(uint32_t) * nb);
    uint32_t n_ord = 0;
    if (!topo_with_loops(fn, loops, lcnt, order, &n_ord, err_buf, err_cap)) return 0;

    char mir_sha[65];
    vir_compute_func_mir_sha256(arena, fn, mir_sha);
    uint32_t base_assume = fn->requires_expr ? VIR_ASSUME_REQUIRES : VIR_ASSUME_NONE;

    unsigned char *mut_loan = lc ? arena_alloc(arena, lc) : NULL;
    if (lc) memset(mut_loan, 0, lc);
    VirVal *entry_env = lc ? arena_alloc(arena, sizeof(*entry_env) * lc) : NULL;
    if (lc) memset(entry_env, 0, sizeof(*entry_env) * lc);
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        uint32_t lid = fn->params[pi].local_id, w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const MirStruct *st = NULL;
        const MirEnum *en = NULL;
        const MirType *pty = fn->params[pi].type;
        const char *ps = vir_fmt(arena, "v_%s", fn->params[pi].name);
        if (lid < lc && vir_array_info(pty, &al, &w, &s, &b)) {
            VirVal av = { .sym = ps, .width = w, .is_signed = s, .is_bool = b,
                          .is_array = 1, .is_scalar_arr = (al <= VIR_SCALAR_ARR_MAX),
                          .array_len = al, .valid = 1 };
            if (av.is_scalar_arr) {
                vir_val_alloc_elems(arena, &av, (uint32_t)al);
                for (uint64_t k = 0; k < al; ++k)
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", ps, (unsigned long long)k);
            }
            entry_env[lid] = av;
            continue;
        }
        if (lid < lc && vir_struct_info(mod, pty, &st)) {
            uint32_t nl = vir_struct_leaf_count(mod, st, 0), cur = 0;
            VirVal sv = { .sym = ps, .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
            vir_val_alloc_elems(arena, &sv, nl);
            vir_struct_init_leaf_syms(arena, mod, st, ps, &sv, &cur, mode, NULL, 0);
            entry_env[lid] = sv;
            if (fn->params[pi].mode != MIR_MODE_OUT && vir_struct_has_inv(st))
                base_assume |= VIR_ASSUME_STRUCT_INV;
            continue;
        }
        if (lid < lc && (vir_slice_info(pty, &w, &s, &b) ||
                         vir_stride_info(pty, &w, &s, &b) ||
                         vir_vec_info(pty, &w, &s, &b))) {
            int is_v = (pty->kind == MIR_TY_VEC);
            int is_stv = (pty->kind == MIR_TY_STRIDE);
            entry_env[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = s, .is_bool = b,
                                       .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                       .slice_len = vir_fmt(arena, "%s__len", ps),
                                       .slice_base = "(_ bv0 64)",
                                       .stride_step = is_stv ? vir_fmt(arena, "%s__step", ps) : NULL,
                                       .vec_cap = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL,
                                       .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            continue;
        }
        if (lid < lc && vir_opaque_seq_info(pty, NULL)) {
            int is_v = (pty->kind == MIR_TY_VEC);
            entry_env[lid] = (VirVal){ .sym = vir_fmt(arena, "%s__opq", ps), .is_slice = 1, .is_opaque_elem = 1,
                                       .is_vec = is_v, .slice_len = vir_fmt(arena, "%s__len", ps),
                                       .slice_base = "(_ bv0 64)",
                                       .vec_cap = is_v ? vir_fmt(arena, "%s__cap", ps) : NULL,
                                       .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            continue;
        }
        if (lid < lc && vir_enum_info(mod, pty, &en)) {
            uint32_t max_p = 0;
            for (uint32_t vi = 0; vi < en->variant_count; ++vi)
                if (en->variants[vi].payload_count > max_p) max_p = en->variants[vi].payload_count;
            VirVal ev = { .sym = ps, .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
            if (max_p) {
                vir_val_alloc_elems(arena, &ev, max_p);
                for (uint32_t k = 0; k < max_p; ++k) ev.elems[k] = vir_fmt(arena, "%s__p%u", ps, k);
            }
            entry_env[lid] = ev;
            continue;
        }
        if (lid < lc && vir_is_opaque_local_ty_mod(mod, pty)) {
            continue;
        }
        if (lid >= lc || !vir_scalar_info_ex(pty, &w, &s, &b, &isf)) {
            snprintf(err_buf, err_cap, "vir-indep: unsupported param"); return 0;
        }
        entry_env[lid] = (VirVal){ .sym = ps, .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
        if (fn->params[pi].mode != MIR_MODE_OUT && fn->params[pi].refinement_name)
            base_assume |= VIR_ASSUME_REFINEMENT;
    }
    for (uint32_t li = 0; li < lc; ++li) {
        if (!fn->locals[li].is_global || entry_env[li].valid) continue;
        uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
        const char *gs = vir_fmt(arena, "g_%u", li);
        if (vir_array_info(fn->locals[li].type, &al, &w, &s, &b)) {
            VirVal av = { .sym = gs, .width = w, .is_signed = s, .is_bool = b,
                          .is_array = 1, .is_scalar_arr = (al <= VIR_SCALAR_ARR_MAX),
                          .array_len = al, .valid = 1 };
            if (av.is_scalar_arr) {
                vir_val_alloc_elems(arena, &av, (uint32_t)al);
                for (uint64_t k = 0; k < al; ++k)
                    av.elems[k] = vir_fmt(arena, "%s__el%llu", gs, (unsigned long long)k);
            }
            entry_env[li] = av;
        } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &s, &b, &isf)) {
            entry_env[li] = (VirVal){ .sym = gs, .width = w, .is_signed = s, .is_bool = b, .valid = 1 };
        }
    }
    const char *fn_entry_dec = NULL;
    const char *const *fn_entry_dec_parts = NULL;
    uint32_t fn_entry_dec_count = 0;
    VirObVec exp = {0};
    if (fn->decreases_expr && fn->decreases_expr[0]) {
        DxVar *dv = NULL; DxSubst *ds = NULL; uint32_t dvc = 0, dsc = 0;
        build_env_subst(arena, fn, entry_env, 0, NULL, 0, NULL, mode, &dv, &dvc, &ds, &dsc);
        const char **dparts = NULL; uint32_t dcnt = 0;
        if (!vir_split_top_level_commas(arena, fn->decreases_expr, &dparts, &dcnt)) {
            snprintf(err_buf, err_cap, "vir-indep: malformed @decreases"); return 0;
        }
        const char **ep = arena_alloc(arena, sizeof(*ep) * dcnt);
        uint32_t def_idx = 0;
        for (uint32_t mi = 0; mi < dcnt; ++mi) {
            DxNode *dn = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, dparts[mi], dv, dvc,
                                    mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap))
                return 0;
            if (mode != VIR_ARITH_MATH_INT && !dx_measure_fits_66(dn)) {
                snprintf(err_buf, err_cap, "vir-indep: @decreases measure exceeds 66-bit BV width");
                return 0;
            }
            DxDefinedOb *ddefs = NULL; uint32_t ddcnt = 0;
            dx_collect_definedness(arena, dn, "v_", ds, dsc, "true", &ddefs, &ddcnt);
            for (uint32_t di = 0; di < ddcnt; ++di, ++def_idx) {
                VirObKind dk = !strcmp(ddefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ddefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                add_ob(arena, &exp, fn, mir_sha, 0, 900u + def_idx, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       fn->line, fn->col, dk, vir_fmt(arena, "dec_def=%u", def_idx),
                       ddefs[di].guard_smt, entry_env, entry_env, ddefs[di].smt_pred, base_assume);
            }
            ep[mi] = vir_dx_to_measure_str(arena, mode, dn, ds, dsc);
        }
        fn_entry_dec_parts = ep;
        fn_entry_dec_count = dcnt;
        fn_entry_dec = ep[0];
    }
    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *rv = NULL; DxSubst *rs = NULL; uint32_t rvc = 0, rsc = 0;
        build_env_subst(arena, fn, entry_env, 0, NULL, 0, NULL, mode, &rv, &rvc, &rs, &rsc);
        DxNode *req = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->req_ast)
                          ? fn->req_ast : NULL;
        int esc = 0;
        if (!req && !dx_parse_and_check(arena, mod, fn->requires_expr, rv, rvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &req, NULL, &esc, err_buf, err_cap))
            return 0;
        if (mode != VIR_ARITH_MATH_INT && !dx_expr_math_width_ok(req, 512u)) {
            snprintf(err_buf, err_cap, "vir-indep: @requires exceeds 512-bit exact math width");
            return 0;
        }
        DxDefinedOb *rdefs = NULL; uint32_t rdcnt = 0;
        dx_collect_definedness(arena, req, "v_", rs, rsc, "true", &rdefs, &rdcnt);
        for (uint32_t di = 0; di < rdcnt; ++di) {
            VirObKind dk = !strcmp(rdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                         : (!strcmp(rdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
            add_ob(arena, &exp, fn, mir_sha, 0, 1000u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   fn->line, fn->col, dk, vir_fmt(arena, "req_def=%u", di),
                   rdefs[di].guard_smt, entry_env, entry_env, rdefs[di].smt_pred, VIR_ASSUME_NONE);
            exp.items[exp.count - 1].is_req_def = 1;
        }
    }
    if (!depth_acyclic && fn->assurance.max_depth > 0 && fn_entry_dec) {
        unsigned long long kb = fn->assurance.max_depth;
        const char *pred = (mode == VIR_ARITH_MATH_INT)
            ? vir_fmt(arena, "(and (<= 0 %s) (< %s %llu))", fn_entry_dec, fn_entry_dec, kb)
            : vir_fmt(arena, "(and (bvsge %s (_ bv0 66)) (bvslt %s (_ bv%llu 66)))", fn_entry_dec, fn_entry_dec, kb);
        add_ob(arena, &exp, fn, mir_sha, 0, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
               fn->line, fn->col, VIR_OB_DEPTH,
               vir_fmt(arena, "max_depth=%llu,measure=%s", kb, fn->decreases_expr),
               "true", entry_env, entry_env, pred, base_assume);
    }

    VirEdge **preds = arena_alloc(arena, sizeof(*preds) * nb);
    uint32_t *pcnt = arena_alloc(arena, sizeof(*pcnt) * nb);
    uint32_t *pcap = arena_alloc(arena, sizeof(*pcap) * nb);
    memset(preds, 0, sizeof(*preds) * nb);
    memset(pcnt, 0, sizeof(*pcnt) * nb);
    memset(pcap, 0, sizeof(*pcap) * nb);

    uint32_t seq = 0, aseq = 0;

    for (uint32_t oi = 0; oi < n_ord; ++oi) {
        uint32_t bi = order[oi];
        const MirBlock *blk = &fn->blocks[bi];
        VirVal *env = lc ? arena_alloc(arena, sizeof(*env) * lc) : NULL;
        if (lc) memset(env, 0, sizeof(*env) * lc);
        const char *pc = "true";
        uint32_t assume = base_assume;

        if (bi == 0) {
            if (lc) memcpy(env, entry_env, sizeof(*env) * lc);
        } else if (pcnt[bi] == 0) {
            continue;
        } else if (pcnt[bi] == 1) {
            pc = preds[bi][0].pc;
            assume = preds[bi][0].assume;
            if (lc) memcpy(env, preds[bi][0].vals, sizeof(*env) * lc);
        } else {
            pc = vir_fmt(arena, "_pc_b%u", bi);
            assume = base_assume;
            for (uint32_t e = 0; e < pcnt[bi]; ++e) assume |= preds[bi][e].assume;
            for (uint32_t li = 0; li < lc; ++li) {
                int ok = 1, same = 1;
                VirVal f = preds[bi][0].vals[li];
                for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                    VirVal ev = preds[bi][e].vals[li];
                    if (!ev.valid || ev.width != f.width || ev.is_signed != f.is_signed ||
                        ev.is_bool != f.is_bool || ev.is_array != f.is_array || ev.array_len != f.array_len ||
                        ev.is_slice != f.is_slice || ev.is_stride != f.is_stride || ev.is_vec != f.is_vec ||
                        ev.is_result != f.is_result || ev.is_option != f.is_option ||
                        ev.is_enum != f.is_enum || ev.en != f.en) {
                        ok = 0; break;
                    }
                    if (strcmp(ev.sym, f.sym) != 0) same = 0;
                    if (f.is_slice && (!ev.slice_len || !f.slice_len || strcmp(ev.slice_len, f.slice_len) != 0 ||
                                       !ev.slice_base || !f.slice_base || strcmp(ev.slice_base, f.slice_base) != 0))
                        same = 0;
                    if (f.is_stride && (!ev.stride_step || !f.stride_step || strcmp(ev.stride_step, f.stride_step) != 0))
                        same = 0;
                    if (f.is_vec && (!ev.vec_cap || !f.vec_cap || strcmp(ev.vec_cap, f.vec_cap) != 0))
                        same = 0;
                    if ((f.is_result || f.is_option) &&
                        ((ev.res_ok == NULL) != (f.res_ok == NULL) ||
                         (ev.res_ok && f.res_ok && strcmp(ev.res_ok, f.res_ok) != 0) ||
                         (ev.res_err == NULL) != (f.res_err == NULL) ||
                         (ev.res_err && f.res_err && strcmp(ev.res_err, f.res_err) != 0)))
                        same = 0;
                    if (f.is_enum && ev.elem_count != f.elem_count) same = 0;
                    if (f.is_enum && same) {
                        for (uint32_t k = 0; k < f.elem_count; ++k) {
                            const char *a = vir_val_get_elem(&ev, k), *b = vir_val_get_elem(&f, k);
                            if ((a == NULL) != (b == NULL) || (a && b && strcmp(a, b) != 0)) { same = 0; break; }
                        }
                    }
                }
                if (!ok) continue;
                if (same) {
                    env[li] = vir_val_clone_elems_copy(arena, &f);
                } else if (f.is_scalar_arr || f.is_struct) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    uint64_t fcnt = f.is_struct ? (uint64_t)vir_struct_leaf_count(mod, f.st, 0) : f.array_len;
                    vir_val_alloc_elems(arena, &mv, (uint32_t)fcnt);
                    for (uint64_t k = 0; k < fcnt; ++k) {
                        const char *fk = vir_val_get_elem(&f, (uint32_t)k);
                        int esame = 1;
                        for (uint32_t e = 1; e < pcnt[bi]; ++e) {
                            const char *ek = vir_val_get_elem(&preds[bi][e].vals[li], (uint32_t)k);
                            if (!ek || !fk || strcmp(ek, fk) != 0) { esame = 0; break; }
                        }
                        if (esame) { mv.elems[k] = fk; continue; }
                        int all_set = (fk != NULL);
                        for (uint32_t e = 1; e < pcnt[bi] && all_set; ++e)
                            if (!vir_val_get_elem(&preds[bi][e].vals[li], (uint32_t)k)) all_set = 0;
                        mv.elems[k] = all_set ? vir_fmt(arena, "_ae%u", aseq++) : NULL;
                    }
                    env[li] = mv;
                } else if (f.is_enum) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    mv.elems = NULL; mv.elem_count = 0;
                    env[li] = mv;
                } else if (f.is_result || f.is_option) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    const MirType *rty = (li < lc) ? fn->locals[li].type : NULL;
                    uint32_t ow = 0, ew = 0; int osgn = 0, ob = 0, esgn = 0, eb = 0;
                    int has_oty = (rty && (rty->kind == MIR_TY_RESULT || rty->kind == MIR_TY_OPTION) &&
                                   vir_scalar_info_ex(rty->inner, &ow, &osgn, &ob, NULL));
                    int has_ety = (rty && rty->kind == MIR_TY_RESULT && vir_scalar_info_ex(rty->error, &ew, &esgn, &eb, NULL));
                    int any_ok = 0, any_err = 0;
                    for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                        if (preds[bi][e].vals[li].res_ok) any_ok = 1;
                        if (preds[bi][e].vals[li].res_err) any_err = 1;
                    }
                    if (any_ok && has_oty) {
                        mv.res_ok = vir_fmt(arena, "_ae%u", aseq++);
                        mv.ok_w = ow; mv.ok_sgn = osgn; mv.ok_bool = ob;
                    } else mv.res_ok = NULL;
                    if (any_err && has_ety) {
                        mv.res_err = vir_fmt(arena, "_ae%u", aseq++);
                        mv.err_w = ew; mv.err_sgn = esgn; mv.err_bool = eb;
                    } else mv.res_err = NULL;
                    mv.ok_val = NULL;
                    mv.err_val = NULL;
                    {
                        const VirVal *uniq_ok = NULL, *uniq_err = NULL;
                        int ok_cnt = 0, err_cnt = 0;
                        for (uint32_t e = 0; e < pcnt[bi]; ++e) {
                            const VirVal *ev = &preds[bi][e].vals[li];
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
                    env[li] = mv;
                } else if (f.is_slice) {
                    VirVal mv = f;
                    mv.sym = vir_fmt(arena, "_s%u", seq++);
                    mv.slice_len = vir_fmt(arena, "_ae%u", aseq++);
                    mv.slice_base = vir_fmt(arena, "_ae%u", aseq++);
                    uint32_t ssrc = f.slice_src_local;
                    for (uint32_t e = 1; e < pcnt[bi]; ++e)
                        if (preds[bi][e].vals[li].slice_src_local != ssrc) { ssrc = MIR_NO_LOCAL; break; }
                    mv.slice_src_local = ssrc;
                    mv.is_full_sub = 0;
                    mv.sub_lo = NULL;
                    if (f.is_stride) mv.stride_step = vir_fmt(arena, "_ae%u", aseq++);
                    if (f.is_vec) mv.vec_cap = vir_fmt(arena, "_ae%u", aseq++);
                    env[li] = mv;
                } else {
                    env[li] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                        .width = f.width, .is_signed = f.is_signed, .is_bool = f.is_bool,
                                        .is_array = f.is_array, .array_len = f.array_len, .valid = 1 };
                }
            }
        }

        int hdr_li = find_loop_by_header(loops, lcnt, bi);
        if (hdr_li >= 0) {
            VirLoop *lp = &loops[hdr_li];
            DxVar *iv = NULL; DxSubst *is = NULL; uint32_t ivc = 0, isc = 0;
            build_env_subst_loop(arena, fn, env, lp, mode, &iv, &ivc, &is, &isc);
            DxNode *in_ = NULL; int esc = 0;
            if (!dx_parse_and_check(arena, mod, lp->inv_expr, iv, ivc,
                                    mode == VIR_ARITH_MATH_INT, 0, 1, &in_, NULL, &esc, err_buf, err_cap)) {
                free(exp.items); return 0;
            }
            DxDefinedOb *ldefs = NULL; uint32_t ldcnt = 0;
            dx_collect_definedness(arena, in_, "v_", is, isc, "true", &ldefs, &ldcnt);
            for (uint32_t di = 0; di < ldcnt; ++di) {
                VirObKind dk = !strcmp(ldefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                             : (!strcmp(ldefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                const char *gpc = (!strcmp(ldefs[di].guard_smt, "true"))
                                      ? pc : vir_fmt(arena, "(and %s %s)", pc, ldefs[di].guard_smt);
                add_ob(arena, &exp, fn, mir_sha, bi, 500u + di, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       blk->term.line, blk->term.col, dk, vir_fmt(arena, "inv_def=%u", di),
                       gpc, entry_env, env, ldefs[di].smt_pred, assume);
            }
            add_ob(arena, &exp, fn, mir_sha, bi, 0, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                   blk->term.line, blk->term.col, VIR_OB_INV_INIT, lp->inv_expr, pc,
                   entry_env, env, vir_dx_to_str(arena, in_, is, isc), assume);
            for (uint32_t li = 0; li < lc; ++li) {
                if (!lp->mod_locals[li]) continue;
                const MirType *ltype = fn->locals[li].type;
                uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t alen = 0;
                const MirStruct *st = NULL;
                const MirEnum *en = NULL;
                int is_arr = vir_array_info(ltype, &alen, &w, &s, &b);
                int is_sl = (!is_arr && (vir_slice_info(ltype, &w, &s, &b) ||
                                         vir_stride_info(ltype, &w, &s, &b) ||
                                         vir_vec_info(ltype, &w, &s, &b)));
                int is_st = (!is_arr && !is_sl && vir_struct_info(mod, ltype, &st));
                int is_en = (!is_arr && !is_sl && !is_st && vir_enum_info(mod, ltype, &en));
                int is_res = (!is_arr && !is_sl && !is_st && !is_en && ltype && ltype->kind == MIR_TY_RESULT);
                int is_opt = (!is_arr && !is_sl && !is_st && !is_en && ltype && ltype->kind == MIR_TY_OPTION);
                const char *hv = vir_fmt(arena, "_lhv%u", seq++);
                if (is_arr && alen <= VIR_SCALAR_ARR_MAX) {
                    VirVal av = { .sym = hv, .width = w, .is_signed = s, .is_bool = b,
                                  .is_array = 1, .is_scalar_arr = 1, .array_len = alen, .valid = 1 };
                    vir_val_alloc_elems(arena, &av, (uint32_t)alen);
                    for (uint64_t k = 0; k < alen; ++k)
                        av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                    env[li] = av;
                    continue;
                }
                if (is_sl) {
                    int is_v = (ltype->kind == MIR_TY_VEC), is_stv = (ltype->kind == MIR_TY_STRIDE);
                    int meta_mod = (!lp->mod_meta_locals || lp->mod_meta_locals[li] || !env[li].valid || !env[li].is_slice);
                    if (!meta_mod) {
                        env[li].sym = hv;
                        continue;
                    }
                    env[li] = (VirVal){ .sym = hv, .width = w, .is_signed = s, .is_bool = b,
                                        .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                        .slice_len = vir_fmt(arena, "%s__len", hv),
                                        .slice_base = "(_ bv0 64)",
                                        .stride_step = is_stv ? vir_fmt(arena, "%s__step", hv) : NULL,
                                        .vec_cap = is_v ? vir_fmt(arena, "%s__cap", hv) : NULL,
                                        .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                    continue;
                }
                if (is_st) {
                    uint32_t nl = vir_struct_leaf_count(mod, st, 0), cur = 0;
                    VirVal sv = { .sym = hv, .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, nl);
                    vir_struct_init_leaf_syms(arena, mod, st, hv, &sv, &cur, mode, NULL, 0);
                    env[li] = sv;
                    if (vir_struct_has_inv(st)) assume |= VIR_ASSUME_STRUCT_INV;
                    continue;
                }
                if (is_en) {
                    env[li] = (VirVal){ .sym = hv, .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
                    continue;
                }
                if (is_res || is_opt) {
                    VirVal rv = { .sym = hv, .width = 64, .is_signed = 1,
                                  .is_result = is_res, .is_option = is_opt, .valid = 1 };
                    uint32_t ow = 0, ew = 0; int os = 0, ob = 0, es = 0, eb = 0;
                    if (ltype->inner && vir_scalar_info_ex(ltype->inner, &ow, &os, &ob, NULL)) {
                        rv.res_ok = vir_fmt(arena, "%s__ok", hv); rv.ok_w = ow; rv.ok_sgn = os; rv.ok_bool = ob;
                    }
                    if (is_res && ltype->error && vir_scalar_info_ex(ltype->error, &ew, &es, &eb, NULL)) {
                        rv.res_err = vir_fmt(arena, "%s__err", hv); rv.err_w = ew; rv.err_sgn = es; rv.err_bool = eb;
                    }
                    env[li] = rv;
                    continue;
                }
                if (!is_arr && !vir_scalar_info_ex(ltype, &w, &s, &b, &isf)) {
                    memset(&env[li], 0, sizeof(env[li]));
                    continue;
                }
                env[li] = (VirVal){ .sym = hv, .width = w, .is_signed = s, .is_bool = b, .is_float = isf,
                                    .is_array = is_arr, .array_len = alen, .valid = 1 };
            }
            pc = vir_fmt(arena, "_linv%u", seq++);
            assume |= VIR_ASSUME_LOOP_INV;
            if (lp->dec_expr && lp->dec_expr[0]) {
                DxVar *hv_v = NULL; DxSubst *hv_s = NULL; uint32_t hvc = 0, hsc = 0;
                build_env_subst_loop(arena, fn, env, lp, mode, &hv_v, &hvc, &hv_s, &hsc);
                const char **lparts = NULL; uint32_t ldc = 0;
                if (!vir_split_top_level_commas(arena, lp->dec_expr, &lparts, &ldc)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: malformed loop @decreases"); return 0;
                }
                const char **ep = arena_alloc(arena, sizeof(*ep) * ldc);
                DxNode **dns = arena_alloc(arena, sizeof(*dns) * ldc);
                uint32_t def_idx = 0, mw = 66u;
                for (uint32_t mi = 0; mi < ldc; ++mi) {
                    DxNode *dn = NULL;
                    if (!dx_parse_and_check(arena, mod, lparts[mi], hv_v, hvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (mode != VIR_ARITH_MATH_INT && !dx_measure_fits_66(dn)) {
                        if (dx_measure_fits_130(dn)) mw = 130u;
                        else {
                            free(exp.items);
                            snprintf(err_buf, err_cap, "vir-indep: loop @decreases measure exceeds 130-bit BV width");
                            return 0;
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
                        add_ob(arena, &exp, fn, mir_sha, bi, 600u + def_idx, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                               blk->term.line, blk->term.col, dk, vir_fmt(arena, "ldec_def=%u", def_idx),
                               gpc, entry_env, env, ldd[di].smt_pred, assume);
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
                free(exp.items);
                snprintf(err_buf, err_cap, "vir-indep: total loop missing @decreases");
                return 0;
            }
        }

        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            int is_ghost_proof = (in->is_ghost && in->op == MIR_OP_CALL && in->callee_name &&
                                  mir_find_func(mod, in->callee_name) &&
                                  mir_find_func(mod, in->callee_name)->assurance.is_proof_fn);
            if (in->is_ghost && !is_ghost_proof) continue;
            if (!is_ghost_proof && !check_no_ghost_leak(fn, in, lc, err_buf, err_cap)) { free(exp.items); return 0; }
            if (in->op == MIR_OP_FINISH_STRUCT) {
                uint32_t sl = (in->has_src_path && in->src_path.proj_count == 0) ? in->src_path.root_local : in->dst_local;
                if (sl < lc && env[sl].is_struct && vir_struct_has_inv(env[sl].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[sl].st, &env[sl], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, env[sl].st->name, pc,
                               entry_env, env, ipred, assume);
                }
                continue;
            }
            int fld_ld = ((in->op == MIR_OP_LOAD || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                          in->has_src_path && in->src_path.proj_count >= 1);
            if (fld_ld) {
                for (uint32_t pk = 0; pk < in->src_path.proj_count; ++pk)
                    if (in->src_path.projs[pk].kind != MIR_PROJ_FIELD) { fld_ld = 0; break; }
            }
            int fld_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                          in->has_dst_path && in->dst_path.proj_count >= 1);
            if (fld_st) {
                for (uint32_t pk = 0; pk < in->dst_path.proj_count; ++pk)
                    if (in->dst_path.projs[pk].kind != MIR_PROJ_FIELD) { fld_st = 0; break; }
            }
            int idx_ld = (in->op == MIR_OP_LOAD && in->has_src_path &&
                          in->src_path.proj_count == 1 &&
                          in->src_path.projs[0].kind == MIR_PROJ_INDEX);
            int idx_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                          in->has_dst_path && in->dst_path.proj_count == 1 &&
                          in->dst_path.projs[0].kind == MIR_PROJ_INDEX);
            int fld_idx_ld = (in->op == MIR_OP_LOAD && in->has_src_path &&
                              in->src_path.proj_count >= 2 &&
                              in->src_path.projs[in->src_path.proj_count - 1].kind == MIR_PROJ_INDEX);
            if (fld_idx_ld) {
                for (uint32_t pk = 0; pk + 1 < in->src_path.proj_count; ++pk)
                    if (in->src_path.projs[pk].kind != MIR_PROJ_FIELD) { fld_idx_ld = 0; break; }
            }
            int fld_idx_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                              in->has_dst_path && in->dst_path.proj_count >= 2 &&
                              in->dst_path.projs[in->dst_path.proj_count - 1].kind == MIR_PROJ_INDEX);
            if (fld_idx_st) {
                for (uint32_t pk = 0; pk + 1 < in->dst_path.proj_count; ++pk)
                    if (in->dst_path.projs[pk].kind != MIR_PROJ_FIELD) { fld_idx_st = 0; break; }
            }
            int deref_ld = (in->op == MIR_OP_LOAD && in->has_src_path &&
                            in->src_path.proj_count == 1 &&
                            in->src_path.projs[0].kind == MIR_PROJ_DEREF &&
                            in->src_path.root_local < lc &&
                            fn->locals[in->src_path.root_local].type &&
                            fn->locals[in->src_path.root_local].type->kind == MIR_TY_VIEW_REF &&
                            vir_scalar_info_ex(fn->locals[in->src_path.root_local].type->inner, NULL, NULL, NULL, NULL));
            int deref_st = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                            in->has_dst_path && in->dst_path.proj_count == 1 &&
                            in->dst_path.projs[0].kind == MIR_PROJ_DEREF &&
                            in->dst_path.root_local < lc &&
                            mut_loan[in->dst_path.root_local] &&
                            fn->locals[in->dst_path.root_local].type &&
                            fn->locals[in->dst_path.root_local].type->kind == MIR_TY_VIEW_REF);
            int is_proj_ok = (in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_LOAN_READ ||
                              in->op == MIR_OP_SUBVIEW || in->op == MIR_OP_FIELD_MOVE ||
                              in->op == MIR_OP_DROP || in->op == MIR_OP_SLICE_LEN);
            if ((!idx_ld && !fld_ld && !fld_idx_ld && !deref_ld && !is_proj_ok && in->has_src_path && in->src_path.proj_count > 0) ||
                (in->has_src2_path && in->src2_path.proj_count > 0) ||
                (!idx_st && !fld_st && !fld_idx_st && !deref_st && in->has_dst_path && in->dst_path.proj_count > 0)) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: projection unsupported"); return 0;
            }
            if (deref_ld) {
                const MirType *it = fn->locals[in->src_path.root_local].type->inner;
                uint32_t iw = 0; int isgn = 0, ib = 0, iisf = 0;
                if (in->dst_local >= lc || !vir_scalar_info_ex(it, &iw, &isgn, &ib, &iisf)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad deref load"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = iw, .is_signed = isgn, .is_bool = ib, .is_float = iisf, .valid = 1 };
                continue;
            }
            if (deref_st) {
                if (!in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad deref store"); return 0;
                }
                continue;
            }
            if (fld_idx_ld) {
                uint32_t sl = in->src_path.root_local, loff = 0, lcnt_f = 0;
                const MirType *fty = NULL;
                uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, ebool = 0;
                const char *idx64 = NULL;
                if (in->dst_local >= lc || sl >= lc || !env[sl].is_struct || !env[sl].st ||
                    !vir_struct_proj_leaf_range(mod, env[sl].st, in->src_path.projs, in->src_path.proj_count - 1,
                                                &loff, &lcnt_f, &fty) || lcnt_f != 1 ||
                    !vir_proj_idx64(arena, &in->src_path.projs[in->src_path.proj_count - 1].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct array load"); return 0;
                }
                if (vir_slice_info(fty, NULL, NULL, NULL) ||
                    vir_stride_info(fty, NULL, NULL, NULL) ||
                    vir_vec_info(fty, NULL, NULL, NULL)) {
                    const VirVal *slv = vir_val_get_sub_val(&env[sl], loff);
                    if (!slv || !slv->valid || !slv->is_slice || slv->is_opaque_elem) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct slice load"); return 0;
                    }
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", slv->sym, slv->slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, slv->slice_len), assume);
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = slv->width, .is_signed = slv->is_signed,
                                                   .is_bool = slv->is_bool, .valid = 1 };
                    continue;
                }
                if (!vir_array_info(fty, &alen, &ew, &esgn, &ebool) ||
                    !vir_val_get_elem(&env[sl], loff)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct array load"); return 0;
                }
                const char *asym = vir_val_get_elem(&env[sl], loff);
                const char *bsig = vir_fmt(arena, "sarr=%s[%llu],idx=%s", asym, (unsigned long long)alen, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)alen), assume);
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = ew, .is_signed = esgn, .is_bool = ebool, .valid = 1 };
                continue;
            }
            if (fld_idx_st) {
                uint32_t dl = in->dst_path.root_local, loff = 0, lcnt_f = 0;
                const MirType *fty = NULL;
                uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, ebool = 0;
                const char *idx64 = NULL;
                if (dl >= lc || !env[dl].is_struct || !env[dl].st ||
                    !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    !vir_struct_proj_leaf_range(mod, env[dl].st, in->dst_path.projs, in->dst_path.proj_count - 1,
                                                &loff, &lcnt_f, &fty) || lcnt_f != 1 ||
                    !vir_proj_idx64(arena, &in->dst_path.projs[in->dst_path.proj_count - 1].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct array store"); return 0;
                }
                if (vir_slice_info(fty, NULL, NULL, NULL) ||
                    vir_stride_info(fty, NULL, NULL, NULL) ||
                    vir_vec_info(fty, NULL, NULL, NULL)) {
                    const VirVal *slv = vir_val_get_sub_val(&env[dl], loff);
                    if (!slv || !slv->valid || !slv->is_slice || slv->is_opaque_elem) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct slice store"); return 0;
                    }
                    VirVal nv = *slv;
                    uint32_t bl = nv.slice_src_local;
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", nv.sym, nv.slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, nv.slice_len), assume);
                    nv.sym = vir_fmt(arena, "_s%u", seq++);
                    vir_val_set_sub_val(arena, &env[dl], loff, &nv);
                    if (bl != MIR_NO_LOCAL && bl < lc) {
                        vir_exp_invalidate_slice_deps(env, lc, bl, dl);
                        if (env[bl].valid && env[bl].is_scalar_arr) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            VirVal bnv = vir_val_clone_elems_copy(arena, &env[bl]);
                            bnv.sym = bhv;
                            for (uint64_t k = 0; k < bnv.array_len; ++k)
                                bnv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            env[bl] = bnv;
                        } else if (env[bl].valid && (env[bl].is_array || env[bl].is_slice)) {
                            env[bl].sym = vir_fmt(arena, "_s%u", seq++);
                        } else {
                            memset(&env[bl], 0, sizeof(env[bl]));
                        }
                    }
                    continue;
                }
                if (!vir_array_info(fty, &alen, &ew, &esgn, &ebool) ||
                    !vir_val_get_elem(&env[dl], loff)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad struct array store"); return 0;
                }
                const char *asym = vir_val_get_elem(&env[dl], loff);
                const char *bsig = vir_fmt(arena, "sarr=%s[%llu],idx=%s", asym, (unsigned long long)alen, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)alen), assume);
                vir_val_set_elem(arena, &env[dl], loff, vir_fmt(arena, "_s%u", seq++));
                continue;
            }
            if (fld_ld) {
                uint32_t sl = in->src_path.root_local;
                if (in->dst_local >= lc || sl >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0;
                }
                if (!env[sl].valid) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[sl].type) ||
                        vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        continue;
                    }
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0;
                }
                uint32_t loff = 0, lcnt_f = 0; const MirType *fty = NULL;
                if (!env[sl].is_struct || !env[sl].st ||
                    !vir_struct_proj_leaf_range(mod, env[sl].st, in->src_path.projs, in->src_path.proj_count,
                                                &loff, &lcnt_f, &fty)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0;
                }
                if (lcnt_f == 1 && vir_scalar_info_ex(fty, NULL, NULL, NULL, NULL)) {
                    const char *lsym = vir_val_get_elem(&env[sl], loff);
                    if (!lsym) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0; }
                    uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
                    vir_scalar_info_ex(fty, &fw, &fsgn, &fib, &fisf);
                    env[in->dst_local] = (VirVal){ .sym = lsym, .width = fw,
                                                   .is_signed = fsgn, .is_bool = fib, .is_float = fisf, .valid = 1 };
                    if (fn->locals[in->dst_local].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                                &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, fw, fsgn,
                               in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                               pc, entry_env, env, rpred, assume);
                    }
                } else if (lcnt_f == 1 && vir_array_info(fty, NULL, NULL, NULL, NULL)) {
                    const char *lsym = vir_val_get_elem(&env[sl], loff);
                    if (!lsym) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0; }
                    uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, eb = 0;
                    vir_array_info(fty, &alen, &ew, &esgn, &eb);
                    env[in->dst_local] = (VirVal){ .sym = lsym, .width = ew, .is_signed = esgn, .is_bool = eb,
                                                   .is_array = 1, .array_len = alen, .valid = 1 };
                } else if (lcnt_f == 1 && (vir_slice_info(fty, NULL, NULL, NULL) ||
                                           vir_stride_info(fty, NULL, NULL, NULL) ||
                                           vir_vec_info(fty, NULL, NULL, NULL))) {
                    const VirVal *slv = vir_val_get_sub_val(&env[sl], loff);
                    if (!slv) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0; }
                    env[in->dst_local] = *slv;
                } else if (fty && fty->kind == MIR_TY_STRUCT) {
                    const MirStruct *sub = mir_find_struct(mod, fty->name);
                    VirVal sv = { .sym = vir_fmt(arena, "_st%u", seq++),
                                  .is_struct = 1, .st = sub, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, lcnt_f);
                    for (uint32_t k = 0; k < lcnt_f; ++k) {
                        const VirVal *sub_v = vir_val_get_sub_val(&env[sl], loff + k);
                        if (sub_v) vir_val_set_sub_val(arena, &sv, k, sub_v);
                        else sv.elems[k] = vir_val_get_elem(&env[sl], loff + k);
                    }
                    env[in->dst_local] = sv;
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field load"); return 0;
                }
                continue;
            }
            if (fld_st) {
                uint32_t dl = in->dst_path.root_local;
                const MirStruct *st = NULL;
                if (dl >= lc || !in->has_src_path || in->src_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field store"); return 0;
                }
                if (!vir_struct_info(mod, fn->locals[dl].type, &st)) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[dl].type)) {
                        memset(&env[dl], 0, sizeof(env[dl]));
                        continue;
                    }
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field store"); return 0;
                }
                uint32_t loff = 0, lcnt_f = 0; const MirType *fty = NULL;
                if (!vir_struct_proj_leaf_range(mod, st, in->dst_path.projs, in->dst_path.proj_count,
                                                &loff, &lcnt_f, &fty) ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field store"); return 0;
                }
                if (!env[dl].is_struct) {
                    env[dl] = (VirVal){ .sym = vir_fmt(arena, "_st%u", seq++),
                                        .is_struct = 1, .st = st, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &env[dl], vir_struct_leaf_count(mod, st, 0));
                }
                const VirVal *srcv = &env[in->src_path.root_local];
                if (lcnt_f == 1 && !srcv->is_struct) {
                    if (srcv->is_slice || srcv->is_vec || srcv->is_stride)
                        vir_val_set_sub_val(arena, &env[dl], loff, srcv);
                    else if (srcv->is_array && srcv->is_scalar_arr)
                        vir_val_set_elem(arena, &env[dl], loff,
                                         vir_materialize_scalar_arr(arena, srcv, &seq, &aseq, NULL, NULL));
                    else
                        vir_val_set_elem(arena, &env[dl], loff, srcv->sym);
                } else if (srcv->is_struct && srcv->elem_count == lcnt_f) {
                    for (uint32_t k = 0; k < lcnt_f; ++k) {
                        const VirVal *sub_v = vir_val_get_sub_val(srcv, k);
                        if (sub_v) vir_val_set_sub_val(arena, &env[dl], loff + k, sub_v);
                        else vir_val_set_elem(arena, &env[dl], loff + k, vir_val_get_elem(srcv, k));
                    }
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad field store"); return 0;
                }
                continue;
            }
            if (idx_ld) {
                uint32_t al = in->src_path.root_local;
                const char *idx64 = NULL;
                if (in->dst_local >= lc || al >= lc || !env[al].valid || env[al].is_opaque_elem ||
                    (!env[al].is_array && !env[al].is_slice) ||
                    !vir_proj_idx64(arena, &in->src_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array load"); return 0;
                }
                if (env[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", env[al].sym, env[al].slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, env[al].slice_len), assume);
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                    continue;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           env[al].sym, (unsigned long long)env[al].array_len, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)env[al].array_len), assume);
                if (env[al].is_scalar_arr && in->src_path.projs[0].index_expr.kind == MIR_SYM_CONST &&
                    in->src_path.projs[0].index_expr.value >= 0 &&
                    (uint64_t)in->src_path.projs[0].index_expr.value < env[al].array_len) {
                    env[in->dst_local] = (VirVal){ .sym = vir_val_get_elem(&env[al], (uint32_t)in->src_path.projs[0].index_expr.value),
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                } else {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = env[al].width, .is_signed = env[al].is_signed,
                                                   .is_bool = env[al].is_bool, .valid = 1 };
                }
                continue;
            }
            if (idx_st) {
                uint32_t al = in->dst_path.root_local;
                const char *idx64 = NULL;
                if (al >= lc || !env[al].valid || (!env[al].is_array && !env[al].is_slice) ||
                    !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    !vir_proj_idx64(arena, &in->dst_path.projs[0].index_expr, lc, env, &idx64)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad array store"); return 0;
                }
                if (env[al].is_slice) {
                    const char *bsig = vir_fmt(arena, "slice=%s[%s],idx=%s", env[al].sym, env[al].slice_len, idx64);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(bvult %s %s)", idx64, env[al].slice_len), assume);
                    env[al].sym = vir_fmt(arena, "_s%u", seq++);
                    if (env[al].slice_src_local != MIR_NO_LOCAL && env[al].slice_src_local < lc) {
                        uint32_t bl = env[al].slice_src_local;
                        vir_exp_invalidate_slice_deps(env, lc, bl, al);
                        if (env[bl].valid && env[bl].is_scalar_arr) {
                            const char *bhv = vir_fmt(arena, "_s%u", seq++);
                            VirVal nv = vir_val_clone_elems_copy(arena, &env[bl]);
                            nv.sym = bhv;
                            for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            env[bl] = nv;
                        } else if (env[bl].valid && (env[bl].is_array || env[bl].is_slice)) {
                            env[bl].sym = vir_fmt(arena, "_s%u", seq++);
                        } else {
                            memset(&env[bl], 0, sizeof(env[bl]));
                        }
                    }
                    vir_exp_invalidate_slice_deps(env, lc, al, al);
                    continue;
                }
                const char *bsig = vir_fmt(arena, "arr=%s[%llu],idx=%s",
                                           env[al].sym, (unsigned long long)env[al].array_len, idx64);
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                       vir_fmt(arena, "(bvult %s (_ bv%llu 64))", idx64, (unsigned long long)env[al].array_len), assume);
                const char *ns = vir_fmt(arena, "_s%u", seq++);
                if (env[al].is_scalar_arr) {
                    const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                    if (ix->kind == MIR_SYM_CONST && ix->value >= 0 && (uint64_t)ix->value < env[al].array_len)
                        vir_val_set_elem(arena, &env[al], (uint32_t)ix->value, env[in->src_path.root_local].sym);
                    else {
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[al]);
                        for (uint64_t k = 0; k < nv.array_len; ++k)
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[al] = nv;
                    }
                }
                env[al].sym = ns;
                vir_exp_invalidate_slice_deps(env, lc, al, al);
                continue;
            }
            if (in->op == MIR_OP_NOP || in->op == MIR_OP_END_SCOPE || in->op == MIR_OP_LOOP_INDEX) continue;
            if (in->op == MIR_OP_CONST_FLOAT) {
                uint32_t w = 0; int s = 0, b = 0, isf = 0;
                if (in->dst_local >= lc || mode == VIR_ARITH_MATH_INT ||
                    !vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &s, &b, &isf) || !isf) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad const float"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_fl%u", seq++),
                                               .width = w, .is_signed = s, .is_float = 1, .valid = 1 };
            } else if (in->op == MIR_OP_CONST_NULL) {
                const MirStruct *nst = NULL;
                uint64_t nal = 0; uint32_t naw = 0; int nasgn = 0, nab = 0;
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad null"); return 0; }
                if (vir_struct_info(mod, fn->locals[in->dst_local].type, &nst)) {
                    uint32_t nl = vir_struct_leaf_count(mod, nst, 0), cur = 0;
                    VirVal sv = { .sym = vir_fmt(arena, "_s%u", seq++), .is_struct = 1, .st = nst, .st_mod = mod, .valid = 1 };
                    vir_val_alloc_elems(arena, &sv, nl);
                    vir_struct_init_leaf_syms(arena, mod, nst, sv.sym, &sv, &cur, mode, NULL, 2);
                    env[in->dst_local] = sv;
                } else if (vir_array_info(fn->locals[in->dst_local].type, &nal, &naw, &nasgn, &nab)) {
                    const char *z = nab ? "false"
                        : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", naw));
                    const char *as = vir_fmt(arena, "_s%u", seq++);
                    VirVal av = { .sym = as, .width = naw, .is_signed = nasgn, .is_bool = nab,
                                  .is_array = 1, .is_scalar_arr = (nal <= VIR_SCALAR_ARR_MAX),
                                  .array_len = nal, .valid = 1 };
                    if (av.is_scalar_arr) {
                        vir_val_alloc_elems(arena, &av, (uint32_t)nal);
                        for (uint64_t k = 0; k < nal; ++k) av.elems[k] = z;
                    }
                    env[in->dst_local] = av;
                } else if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                } else {
                    uint32_t w = 0; int sgn = 0, ib = 0;
                    if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad null type"); return 0;
                    }
                    env[in->dst_local] = (VirVal){
                        .sym = ib ? "false" : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", w)),
                        .width = w, .is_signed = sgn, .is_bool = ib, .valid = 1
                    };
                }
            } else if (in->op == MIR_OP_CONST_INT || in->op == MIR_OP_CONST_BOOL) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad dst"); return 0; }
                uint32_t w = 0; int s = 0, b = 0;
                vir_scalar_info(fn->locals[in->dst_local].type, &w, &s, &b);
                env[in->dst_local] = (VirVal){
                    .sym = (in->op == MIR_OP_CONST_BOOL || b) ? (in->int_imm ? "true" : "false")
                                                              : vir_const_str_inst(arena, mode, in, w, s),
                    .width = w, .is_signed = s, .is_bool = (in->op == MIR_OP_CONST_BOOL) ? 1 : b, .valid = 1
                };
                if (in->op == MIR_OP_CONST_INT && fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, w, s,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad copy/load"); return 0;
                }
                if (!env[in->src_path.root_local].valid) {
                    if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->src_path.root_local].type) ||
                        vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_local].type)) {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        continue;
                    }
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad copy/load"); return 0;
                }
                env[in->dst_local] = vir_val_clone_elems_copy(arena, &env[in->src_path.root_local]);
                if (fn->locals[in->dst_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_local].refinement_name,
                                            &env[in->dst_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           env[in->dst_local].width, env[in->dst_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_STORE || in->op == MIR_OP_GLOBAL_STORE) {
                if (!in->has_dst_path || in->dst_path.root_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad store"); return 0;
                }
                if (!env[in->src_path.root_local].valid) {
                    if (in->op == MIR_OP_STORE &&
                        (vir_is_opaque_local_ty_mod(mod, fn->locals[in->src_path.root_local].type) ||
                         vir_is_opaque_local_ty_mod(mod, fn->locals[in->dst_path.root_local].type))) {
                        memset(&env[in->dst_path.root_local], 0, sizeof(env[in->dst_path.root_local]));
                        continue;
                    }
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad store"); return 0;
                }
                env[in->dst_path.root_local] = vir_val_clone_elems_copy(arena, &env[in->src_path.root_local]);
                {
                    VirVal *dv = &env[in->dst_path.root_local];
                    uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                    if (dv->valid && !dv->is_bool && !dv->is_float && !dv->is_array &&
                        !dv->is_slice && !dv->is_struct && !dv->is_enum && !dv->is_result && !dv->is_option &&
                        vir_scalar_info_ex(fn->locals[in->dst_path.root_local].type, &dw, &dsgn, &dib, &disf) &&
                        !dib && !disf && (dv->width != dw || dv->is_signed != dsgn)) {
                        if (mode == VIR_ARITH_BV && dv->width != dw && vir_bv_coerce(arena, dv, dw, 0))
                            dv->sym = vir_fmt(arena, "_s%u", seq++);
                        dv->width = dw;
                        dv->is_signed = dsgn;
                    }
                }
                if (fn->locals[in->dst_path.root_local].refinement_name) {
                    const char *rpred = NULL;
                    if (!vir_build_ref_pred(arena, mod, fn->locals[in->dst_path.root_local].refinement_name,
                                            &env[in->dst_path.root_local], mode, &rpred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                           env[in->dst_path.root_local].width, env[in->dst_path.root_local].is_signed,
                           in->line, in->col, VIR_OB_REFINEMENT, fn->locals[in->dst_path.root_local].refinement_name,
                           pc, entry_env, env, rpred, assume);
                }
            } else if (in->op == MIR_OP_SLICE_LEN) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len"); return 0;
                }
                VirVal sv = {0};
                if (in->src_path.proj_count > 0) {
                    if (!vir_resolve_proj_val(arena, mod, &env[in->src_path.root_local], &in->src_path, &sv)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len"); return 0;
                    }
                } else if (env[in->src_path.root_local].valid) {
                    sv = env[in->src_path.root_local];
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len"); return 0;
                }
                if (sv.is_slice && sv.slice_len)
                    env[in->dst_local] = (VirVal){ .sym = sv.slice_len, .width = 64, .is_signed = 1, .valid = 1 };
                else if (sv.is_array)
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len),
                                                   .width = 64, .is_signed = 1, .valid = 1 };
                else { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice len target"); return 0; }
            } else if (in->op == MIR_OP_SLICE_SUB) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported slice sub"); return 0;
                }
                uint32_t src_l = in->src_path.root_local;
                VirVal sv = env[src_l];
                if (!sv.is_slice && !sv.is_array) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: slice sub non-sequence"); return 0;
                }
                if (sv.is_opaque_elem) {
                    unsigned flags = (unsigned)in->int_imm;
                    if (flags & MIR_SLICE_UTF8) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: opaque utf8 slice sub"); return 0;
                    }
                    const char *arr_s = sv.sym;
                    const char *base_len = sv.is_slice ? sv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                    const char *base_off = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                    const char *lo = NULL, *nl_raw = NULL, *step_s = NULL, *bpred = NULL;
                    int exact = 1;
                    if (!vir_resolve_slice_sub_bounds_ex(arena, in, env, lc, base_len, NULL,
                                                         &lo, &nl_raw, &step_s, &bpred, &exact, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (!(flags & MIR_SLICE_OPTION)) {
                        const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env, bpred, assume);
                    }
                    const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                    const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                    (void)base_off;
                    VirVal sub_v = { .sym = arr_s, .is_slice = 1, .is_opaque_elem = 1,
                                     .is_stride = (step_s != NULL), .stride_step = step_s,
                                     .slice_len = nl_s, .slice_base = nb_s,
                                     .slice_src_local = src_l, .valid = 1 };
                    if (flags & MIR_SLICE_OPTION) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = sub_v;
                        env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1,
                                                       .is_option = 1, .ok_val = pvc, .valid = 1 };
                    } else {
                        env[in->dst_local] = sub_v;
                    }
                    continue;
                }
                const char *arr_s = sv.sym;
                const char *base_len = sv.is_slice ? sv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                const char *base_off = sv.is_slice && sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                if (sv.is_array && sv.is_scalar_arr) { (void)aseq++; arr_s = vir_fmt(arena, "_s%u", seq++); }
                unsigned flags = (unsigned)in->int_imm;
                const char *utf8_bytes = (flags & MIR_SLICE_UTF8) && sv.width == 8 && !sv.is_bool ? arr_s : NULL;
                const char *lo = NULL, *nl_raw = NULL, *step_s = NULL, *bpred = NULL;
                int exact = 1;
                if (!vir_resolve_slice_sub_bounds_ex(arena, in, env, lc, base_len, utf8_bytes,
                                                     &lo, &nl_raw, &step_s, &bpred, &exact, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                if (!(flags & MIR_SLICE_OPTION)) {
                    const char *bsig = vir_fmt(arena, "sub=%s[%s,len=%s],base=%s", arr_s, lo, nl_raw, base_len);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env, bpred, assume);
                }
                const char *nb_s = vir_fmt(arena, "_s%u", seq++);
                const char *nl_s = vir_fmt(arena, "_s%u", seq++);
                const char *eff_step = (sv.is_slice && sv.is_stride && sv.stride_step)
                    ? (step_s ? vir_fmt(arena, "(bvmul %s %s)", sv.stride_step, step_s) : sv.stride_step)
                    : step_s;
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
                    VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = sub_v;
                    env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1,
                                                   .is_option = 1, .ok_val = pvc, .valid = 1 };
                } else {
                    env[in->dst_local] = sub_v;
                }
                const MirType *dty_sub = in->dst_local < lc ? fn->locals[in->dst_local].type : NULL;
                const MirType *vty_sub = ((flags & MIR_SLICE_OPTION) && dty_sub && dty_sub->kind == MIR_TY_OPTION)
                    ? dty_sub->inner : dty_sub;
                int is_mut_sub = ((flags & MIR_SLICE_WRITE_TARGET) != 0) ||
                    (vty_sub && (vty_sub->kind == MIR_TY_VIEW_SLICE || vty_sub->kind == MIR_TY_STRIDE ||
                                 vty_sub->kind == MIR_TY_VIEW_REF) &&
                     vty_sub->access == MIR_ORIGIN_MUT);
                if (is_mut_sub) {
                    if (env[src_l].valid && env[src_l].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[src_l]);
                        nv.sym = vir_fmt(arena, "_s%u", seq++);
                        for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[src_l] = nv;
                    } else if (env[src_l].valid && (env[src_l].is_array || env[src_l].is_slice)) {
                        env[src_l].sym = vir_fmt(arena, "_s%u", seq++);
                    }
                    if (root_src != src_l && root_src < lc) {
                        if (env[root_src].valid && env[root_src].is_scalar_arr) {
                            VirVal nv = vir_val_clone_elems_copy(arena, &env[root_src]);
                            nv.sym = vir_fmt(arena, "_s%u", seq++);
                            for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                            env[root_src] = nv;
                        } else if (env[root_src].valid && (env[root_src].is_array || env[root_src].is_slice)) {
                            env[root_src].sym = vir_fmt(arena, "_s%u", seq++);
                        }
                    }
                }
            } else if (in->op == MIR_OP_SLICE_FILL) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->dst_path.root_local].is_slice ||
                    env[in->dst_path.root_local].is_opaque_elem ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice fill"); return 0;
                }
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = env[dl];
                if (!vir_bv_coerce(arena, &env[in->src_path.root_local], dsv.width, dsv.is_bool)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice fill value"); return 0;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc && env[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (env[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[bl] = nv;
                    }
                    env[bl].sym = na;
                    vir_exp_invalidate_slice_deps(env, lc, bl, dl);
                }
                vir_exp_invalidate_slice_deps(env, lc, dl, dl);
            } else if (in->op == MIR_OP_SLICE_COPY) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy"); return 0;
                }
                uint32_t dl = in->dst_path.root_local, sl = in->src_path.root_local;
                VirVal dsv = env[dl], ssv = env[sl];
                if ((!dsv.is_slice && !dsv.is_array) || (!ssv.is_slice && !ssv.is_array)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy types"); return 0;
                }
                if (dsv.is_opaque_elem || ssv.is_opaque_elem) {
                    if (!dsv.is_opaque_elem || !ssv.is_opaque_elem) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy types"); return 0;
                    }
                    const char *dlen = dsv.is_slice ? dsv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)dsv.array_len);
                    const char *slen = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                    if (!fallible_cp) {
                        const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                               vir_fmt(arena, "(= %s %s)", dlen, slen), assume);
                    }
                    const MirType *dty_cp = mir_resolve_path_type(mod, fn, &in->dst_path);
                    if (check_no_abort && dty_cp && dty_cp->inner &&
                        mir_type_has_unverified_destructor(mod, fn, dty_cp->inner)) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "destructor_safety", pc, entry_env, env, "false", assume);
                    }
                    if (fn->assurance.is_total && dty_cp && dty_cp->inner &&
                        vir_elem_dtor_not_total(mod, dty_cp->inner)) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_TERMINATION, "implicit destructor", pc, entry_env, env, "false", assume);
                    }
                    if (dty_cp && dty_cp->inner && mir_type_has_impure_destructor(mod, dty_cp->inner)) {
                        vir_havoc_globals(arena, fn, env, lc, mode, &seq, &aseq, NULL, NULL);
                    }
                    if (fallible_cp) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                       .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                    }
                    continue;
                }
                if (dsv.width != ssv.width || dsv.is_bool != ssv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice copy types"); return 0;
                }
                const char *dlen = dsv.is_slice ? dsv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)dsv.array_len);
                const char *slen = ssv.is_slice ? ssv.slice_len
                    : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                if (ssv.is_array && ssv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                if (dsv.is_array && dsv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                int fallible_cp = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                if (!fallible_cp) {
                    const char *bsig = vir_fmt(arena, "copy_dst=%s,src=%s", dlen, slen);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           vir_fmt(arena, "(= %s %s)", dlen, slen), assume);
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                if (dsv.is_array && dsv.is_scalar_arr) {
                    VirVal nv = vir_val_clone_elems_copy(arena, &env[dl]);
                    for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                    env[dl] = nv;
                }
                uint32_t bl = (dsv.is_slice && dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc)
                    ? dsv.slice_src_local
                    : (in->arg_count >= 1 && in->args[0].path.proj_count == 0 && in->args[0].path.root_local < lc
                       ? in->args[0].path.root_local : MIR_NO_LOCAL);
                if (bl != MIR_NO_LOCAL && bl != dl && env[bl].valid) {
                    if (env[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[bl] = nv;
                    }
                    env[bl].sym = na;
                    vir_exp_invalidate_slice_deps(env, lc, bl, dl);
                }
                vir_exp_invalidate_slice_deps(env, lc, dl, dl);
                if (fallible_cp) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = dlen, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
            } else if (in->op == MIR_OP_SLICE_SORT) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].valid || !env[in->dst_path.root_local].is_slice ||
                    env[in->dst_path.root_local].is_stride || env[in->dst_path.root_local].is_opaque_elem) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice sort"); return 0;
                }
                uint32_t dl = in->dst_path.root_local;
                VirVal dsv = env[dl];
                const char *na = vir_fmt(arena, "_s%u", seq++);
                env[dl].sym = na;
                if (dsv.slice_src_local != MIR_NO_LOCAL && dsv.slice_src_local < lc && env[dsv.slice_src_local].valid) {
                    uint32_t bl = dsv.slice_src_local;
                    if (env[bl].is_scalar_arr) {
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[bl]);
                        for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[bl] = nv;
                    }
                    env[bl].sym = na;
                    vir_exp_invalidate_slice_deps(env, lc, bl, dl);
                }
                vir_exp_invalidate_slice_deps(env, lc, dl, dl);
            } else if (in->op == MIR_OP_SLICE_COMPARE) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice compare"); return 0;
                }
                VirVal lv = env[in->src_path.root_local], rv = env[in->src2_path.root_local];
                if ((!lv.is_slice && !lv.is_array) || (!rv.is_slice && !rv.is_array) ||
                    lv.width != rv.width || lv.is_bool != rv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice compare types"); return 0;
                }
                if (lv.is_array && lv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                if (rv.is_array && rv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_SLICE_QUERY) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.proj_count > 0 || in->src2_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                if ((!sv.is_slice && !sv.is_array) ||
                    !vir_bv_coerce(arena, &env[in->src2_path.root_local], sv.width, sv.is_bool)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query types"); return 0;
                }
                if (sv.is_array && sv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                if (in->int_imm == MIR_SLICE_CONTAINS) {
                    const char *csym = vir_fmt(arena, "_s%u", seq++);
                    (void)aseq++;
                    env[in->dst_local] = (VirVal){ .sym = csym, .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_FIND) {
                    const char *tsym = vir_fmt(arena, "_s%u", seq++);
                    const char *isym = vir_fmt(arena, "_ae%u", aseq++);
                    env[in->dst_local] = (VirVal){ .sym = tsym, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = isym, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                } else if (in->int_imm == MIR_SLICE_COUNT_MATCHES) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = 64, .is_signed = 0, .valid = 1 };
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad slice query kind"); return 0;
                }
            } else if (in->op == MIR_OP_VEC_EDIT) {
                unsigned kind = (unsigned)in->int_imm & MIR_VEC_EDIT_KIND_MASK;
                unsigned flags = (unsigned)in->int_imm >> MIR_VEC_EDIT_RANGE_SHIFT;
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit"); return 0;
                }
                uint32_t vl = in->dst_path.root_local;
                VirVal vv = env[vl];
                if (vv.is_opaque_elem) {
                    if (kind != MIR_VEC_DRAIN) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad opaque vec edit"); return 0;
                    }
                    const char *added = "(_ bv0 64)";
                    const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                    const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                    if (!vir_resolve_vec_edit_bounds(arena, in, env, lc, vv.slice_len, vv.vec_cap, added,
                                                     kind, flags, &lo, &hi, &step_s, &has_step,
                                                     &new_len_expr, &bounds, &fits_cap)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit range"); return 0;
                    }
                    int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                    if (!fallible) {
                        const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                               in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env, bounds, assume);
                    }
                    const MirType *vty_ve = mir_resolve_path_type(mod, fn, &in->dst_path);
                    if (check_no_abort && vty_ve && vty_ve->inner &&
                        mir_type_has_unverified_destructor(mod, fn, vty_ve->inner)) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_BOUNDS, "destructor_safety", pc, entry_env, env, "false", assume);
                    }
                    if (fn->assurance.is_total && vty_ve && vty_ve->inner &&
                        vir_elem_dtor_not_total(mod, vty_ve->inner)) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_TERMINATION, "implicit destructor", pc, entry_env, env, "false", assume);
                    }
                    if (vty_ve && vty_ve->inner && mir_type_has_impure_destructor(mod, vty_ve->inner)) {
                        vir_havoc_globals(arena, fn, env, lc, mode, &seq, &aseq, NULL, NULL);
                    }
                    env[vl].slice_len = vir_fmt(arena, "_s%u", seq++);
                    if (fallible) {
                        const char *tag = vir_fmt(arena, "_s%u", seq++);
                        env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                       .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                    }
                    continue;
                }
                const char *added = NULL;
                if (kind == MIR_VEC_DRAIN) added = "(_ bv0 64)";
                else if (kind == MIR_VEC_INSERT) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                        !vir_bv_coerce(arena, &env[in->src_path.root_local], vv.width, vv.is_bool)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec insert"); return 0;
                    }
                    added = "(_ bv1 64)";
                } else if (kind == MIR_VEC_EXTEND || kind == MIR_VEC_SPLICE) {
                    if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec splice src"); return 0;
                    }
                    VirVal ssv = env[in->src_path.root_local];
                    if (!ssv.valid || (!ssv.is_slice && !ssv.is_array) ||
                        ssv.width != vv.width || ssv.is_bool != vv.is_bool) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec splice types"); return 0;
                    }
                    added = ssv.is_slice ? ssv.slice_len
                        : vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ssv.array_len);
                    if (ssv.is_array && ssv.is_scalar_arr) { (void)aseq++; (void)aseq++; }
                } else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit kind"); return 0;
                }
                const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = NULL;
                const char *new_len_expr = NULL, *bounds = NULL, *fits_cap = NULL;
                if (!vir_resolve_vec_edit_bounds(arena, in, env, lc, vv.slice_len, vv.vec_cap, added,
                                                 kind, flags, &lo, &hi, &step_s, &has_step,
                                                 &new_len_expr, &bounds, &fits_cap)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec edit range"); return 0;
                }
                int fallible = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc);
                if (!fallible) {
                    const char *bsig = vir_fmt(arena, "vec_edit=%s:k%u:f%u", vv.sym, kind, flags);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, bsig, pc, entry_env, env,
                           (kind == MIR_VEC_DRAIN) ? bounds : fits_cap, assume);
                } else if (kind != MIR_VEC_DRAIN) {
                    (void)aseq++;
                }
                const char *na = vir_fmt(arena, "_s%u", seq++);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *nc = (fallible && kind != MIR_VEC_DRAIN) ? vir_fmt(arena, "_s%u", seq++) : vv.vec_cap;
                if (fallible && kind != MIR_VEC_DRAIN) (void)aseq++;
                env[vl].sym = na; env[vl].slice_len = nl; env[vl].vec_cap = nc;
                if (fallible) {
                    const char *tag = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = tag, .width = 64, .is_signed = 1, .is_option = 1,
                                                   .res_ok = new_len_expr, .ok_w = 64, .ok_sgn = 1, .valid = 1 };
                }
            } else if (in->op == MIR_OP_VEC_NEW) {
                uint32_t ew = 0; int es = 0, eb = 0;
                if (in->dst_local >= lc || !vir_vec_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec new"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++), .width = ew, .is_signed = es,
                                               .is_bool = eb, .is_slice = 1, .is_vec = 1,
                                               .slice_len = "(_ bv0 64)", .slice_base = "(_ bv0 64)",
                                               .vec_cap = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            } else if (in->op == MIR_OP_VEC_CAPACITY) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec cap"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = env[in->src_path.root_local].vec_cap,
                                               .width = 64, .is_signed = 1, .valid = 1 };
            } else if (in->op == MIR_OP_VEC_RESERVE) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec reserve"); return 0;
                }
                if ((check_no_abort && !fn->assurance.is_abort_on_oom && in->dst_local == MIR_NO_LOCAL) ||
                    fn->assurance.is_strong_fault_rollback) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, "vec_reserve", pc,
                           entry_env, env, "false", assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const char *vr = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_path.root_local].vec_cap = vir_fmt(arena, "_s%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = vr, .width = 1, .is_bool = 1, .valid = 1 };
                } else {
                    env[in->dst_path.root_local].vec_cap = vir_fmt(arena, "_s%u", seq++);
                }
            } else if (in->op == MIR_OP_VEC_PUSH) {
                if (!in->has_dst_path || in->dst_path.proj_count > 0 || in->dst_path.root_local >= lc ||
                    !env[in->dst_path.root_local].is_vec || !in->has_src_path || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec push"); return 0;
                }
                uint32_t vl = in->dst_path.root_local;
                const char *olen = env[vl].slice_len;
                const char *ocap = env[vl].vec_cap;
                if (check_no_abort && !fn->assurance.is_abort_on_oom) {
                    const char *room = ocap ? vir_fmt(arena, "(bvult %s %s)", olen, ocap) : "false";
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_push_cap=%s", olen), pc,
                           entry_env, env, room, assume);
                }
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                       in->line, in->col, VIR_OB_OVERFLOW, vir_fmt(arena, "vec_push=%s", olen), pc,
                       entry_env, env, vir_fmt(arena, "(bvult %s (_ bv18446744073709551615 64))", olen), assume);
                env[vl].sym = vir_fmt(arena, "_s%u", seq++);
                env[vl].slice_len = vir_fmt(arena, "_s%u", seq++);
                env[vl].vec_cap = vir_fmt(arena, "_s%u", seq++);
            } else if (in->op == MIR_OP_VEC_POP) {
                if (!in->has_src_path || in->src_path.proj_count > 0 || in->src_path.root_local >= lc ||
                    !env[in->src_path.root_local].is_vec) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad vec pop"); return 0;
                }
                uint32_t vl = in->src_path.root_local;
                const char *olen = env[vl].slice_len;
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_SUB, 64, 0,
                       in->line, in->col, VIR_OB_BOUNDS, vir_fmt(arena, "vec_pop=%s", olen), pc,
                       entry_env, env, vir_fmt(arena, "(bvugt %s (_ bv0 64))", olen), assume);
                const char *nl = vir_fmt(arena, "_s%u", seq++);
                const char *ev = vir_fmt(arena, "_s%u", seq++);
                env[vl].slice_len = nl;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    env[in->dst_local] = (VirVal){ .sym = ev, .width = env[vl].width,
                                                   .is_signed = env[vl].is_signed, .is_bool = env[vl].is_bool, .valid = 1 };
            } else if (in->op == MIR_OP_UNOP) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad unop"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = sv.width, .is_signed = sv.is_signed, .is_bool = sv.is_bool,
                                               .is_float = sv.is_float, .valid = 1 };
            } else if (in->op == MIR_OP_CMP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad cmp"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
            } else if (in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) {
                if (in->dst_local >= lc || !in->has_src_path || !in->has_src2_path ||
                    in->src_path.root_local >= lc || in->src2_path.root_local >= lc ||
                    !env[in->src_path.root_local].valid || !env[in->src2_path.root_local].valid ||
                    (mode == VIR_ARITH_MATH_INT && !vir_op_is_math_int_ok(in->op, in->sub_op))) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad binop"); return 0;
                }
                VirVal lv = env[in->src_path.root_local], rv = env[in->src2_path.root_local];
                if (lv.is_bool && rv.is_bool) {
                    if (in->op != MIR_OP_WRAP_BINOP ||
                        (in->sub_op != MIR_BIN_AND && in->sub_op != MIR_BIN_OR && in->sub_op != MIR_BIN_XOR)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad bool binop"); return 0;
                    }
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    continue;
                }
                if (lv.is_bool || rv.is_bool) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: mismatched bool binop"); return 0;
                }
                if (lv.is_float || rv.is_float) {
                    if (mode == VIR_ARITH_MATH_INT) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: float in math_int"); return 0; }
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = lv.width, .is_signed = 1, .is_float = 1, .valid = 1 };
                    continue;
                }
                uint32_t w = lv.width; int sgn = lv.is_signed;
                const char *opsig = vir_fmt(arena, "lhs=%s:%c%u,rhs=%s:%c%u",
                                            lv.sym, sgn ? 'i' : 'u', w, rv.sym, rv.is_signed ? 'i' : 'u', w);
                int chk = (in->op == MIR_OP_CHECKED_BINOP);
                if (in->sub_op == MIR_BIN_DIV || in->sub_op == MIR_BIN_MOD) {
                    if (mode == VIR_ARITH_MATH_INT && sgn) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: signed div/mod unsupported in MATH_INT"); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_DIV0, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_DIV0), assume);
                    if (sgn) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                               VIR_OB_INT_MIN_DIV, opsig, pc, entry_env, env,
                               indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_INT_MIN_DIV), assume);
                    } else if (mode == VIR_ARITH_BV && in->sub_op == MIR_BIN_MOD) {
                        assume |= VIR_ASSUME_EUCLID_UMOD;
                    }
                } else if (chk && in->sub_op == MIR_BIN_ADD) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (chk && in->sub_op == MIR_BIN_SUB) {
                    VirObKind k = sgn ? VIR_OB_OVERFLOW : VIR_OB_UNDERFLOW;
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           k, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, k), assume);
                } else if (chk && in->sub_op == MIR_BIN_MUL) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_OVERFLOW, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_OVERFLOW), assume);
                } else if (mode == VIR_ARITH_BV && (in->sub_op == MIR_BIN_SHL || in->sub_op == MIR_BIN_SHR)) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, w, sgn, in->line, in->col,
                           VIR_OB_SHIFT_OOB, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, w, sgn, lv.sym, rv.sym, w, sgn, VIR_OB_SHIFT_OOB), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = w, .is_signed = sgn, .is_bool = 0, .valid = 1 };
            } else if (in->op == MIR_OP_CAST) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.root_local >= lc || !env[in->src_path.root_local].valid) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad cast"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                uint32_t dw = 0; int dsgn = 0, dib = 0, disf = 0;
                if (!vir_scalar_info_ex(fn->locals[in->dst_local].type, &dw, &dsgn, &dib, &disf)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-int cast"); return 0;
                }
                if (sv.is_bool && !dib && !disf) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
                    continue;
                }
                if (sv.is_bool && dib) {
                    env[in->dst_local] = sv;
                    continue;
                }
                if (!sv.is_bool && !sv.is_float && dib) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = 1, .is_signed = 0, .is_bool = 1, .valid = 1 };
                    continue;
                }
                if (sv.is_bool || dib) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-int cast"); return 0;
                }
                if (sv.is_float != disf) {
                    if (check_no_abort && sv.is_float && !disf && in->int_imm == MIR_CAST_CHECKED) {
                        const char *opsig = vir_fmt(arena, "float_to_int=%s:f%u->%c%u",
                                                    sv.sym, sv.width, dsgn ? 'i' : 'u', dw);
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn,
                               in->line, in->col, VIR_OB_CAST_RANGE, opsig, pc, entry_env, env, "false", assume);
                    }
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++), .width = dw,
                                                   .is_signed = disf ? 1 : dsgn, .is_float = disf, .valid = 1 };
                    continue;
                }
                if (sv.is_float && disf) {
                    env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                   .width = dw, .is_signed = 1, .is_float = 1, .valid = 1 };
                    continue;
                }
                if (in->int_imm == MIR_CAST_CHECKED) {
                    const char *opsig = vir_fmt(arena, "src=%s:%c%u->%c%u",
                                                sv.sym, sv.is_signed ? 'i' : 'u', sv.width, dsgn ? 'i' : 'u', dw);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, in->sub_op, dw, dsgn, in->line, in->col,
                           VIR_OB_CAST_RANGE, opsig, pc, entry_env, env,
                           indep_arith_pred(arena, mode, in->sub_op, dw, dsgn, sv.sym, NULL, sv.width, sv.is_signed, VIR_OB_CAST_RANGE), assume);
                }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = dw, .is_signed = dsgn, .is_bool = 0, .valid = 1 };
            } else if (in->op == MIR_OP_CALL) {
                const MirFunc *callee = in->callee_name ? mir_find_func(mod, in->callee_name) : NULL;
                if (!callee || in->arg_count != callee->param_count) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported call"); return 0;
                }
                if (callee->is_extern) {
                    if (check_no_abort && !callee->is_stdc_builtin &&
                        !mir_trust_runtime_builtin(mod, callee) && !callee->assurance.is_no_abort) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_REQUIRES,
                               vir_fmt(arena, "extern=%s", callee->name), pc, entry_env, env, "false", assume);
                    }
                    for (uint32_t li = 0; li < lc; ++li)
                        if (fn->locals[li].is_global) memset(&env[li], 0, sizeof(env[li]));
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        if (rl < lc) {
                            memset(&env[rl], 0, sizeof(env[rl]));
                            vir_exp_invalidate_slice_deps(env, lc, rl, rl);
                        }
                    }
                    if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        const MirType *dty = fn->locals[in->dst_local].type;
                        uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                        if (vir_scalar_info_ex(dty, &w, &sgn, &ib, &isf)) {
                            env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_cr%u", seq++), .width = w,
                                                           .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                        } else if (vir_slice_info(dty, &w, &sgn, &ib) || vir_stride_info(dty, &w, &sgn, &ib) || vir_vec_info(dty, &w, &sgn, &ib)) {
                            int is_v = (dty->kind == MIR_TY_VEC), is_stv = (dty->kind == MIR_TY_STRIDE);
                            const char *rs = vir_fmt(arena, "_cr%u", seq++);
                            env[in->dst_local] = (VirVal){ .sym = rs, .width = w, .is_signed = sgn, .is_bool = ib,
                                                           .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                                           .slice_len = vir_fmt(arena, "%s__len", rs),
                                                           .slice_base = "(_ bv0 64)",
                                                           .stride_step = is_stv ? vir_fmt(arena, "%s__step", rs) : NULL,
                                                           .vec_cap = is_v ? vir_fmt(arena, "%s__cap", rs) : NULL,
                                                           .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                        } else {
                            memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        }
                    }
                    continue;
                }
                VirVal *pre_args = callee->param_count ? arena_alloc(arena, sizeof(VirVal) * callee->param_count) : NULL;
                uint32_t cs_cap = 16u;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (in->args[ai].path.root_local >= lc) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad call arg"); return 0;
                    }
                    if (in->args[ai].path.proj_count > 0) {
                        if (callee->params[ai].mode == MIR_MODE_MUT || callee->params[ai].mode == MIR_MODE_OUT ||
                            !vir_resolve_proj_val(arena, mod, &env[in->args[ai].path.root_local],
                                                  &in->args[ai].path, &pre_args[ai])) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad call arg"); return 0;
                        }
                    } else if (!env[in->args[ai].path.root_local].valid) {
                        if (vir_is_opaque_local_ty_mod(mod, fn->locals[in->args[ai].path.root_local].type)) {
                            memset(&pre_args[ai], 0, sizeof(pre_args[ai]));
                            continue;
                        }
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad call arg"); return 0;
                    } else {
                        pre_args[ai] = vir_val_clone_elems_copy(arena, &env[in->args[ai].path.root_local]);
                    }
                    VirVal pv = pre_args[ai];
                    cs_cap += 4u + (pv.is_struct && pv.st ? vir_struct_leaf_count(mod, pv.st, 0) * 2u : 0u) +
                              (pv.is_scalar_arr ? (uint32_t)pv.array_len : 0u);
                }
                DxVar *cv = arena_alloc(arena, sizeof(DxVar) * (callee->param_count + 4u));
                DxSubst *cs = arena_alloc(arena, sizeof(DxSubst) * cs_cap);
                uint32_t cvc = 0, csc = 0;
                for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                    if (!pre_args[ai].valid) continue;
                    VirVal av = pre_args[ai];
                    DxSort ds;
                    if (!dx_sort_from_mir_type(callee->params[ai].type, mode == VIR_ARITH_MATH_INT, &ds)) {
                        if (av.is_result || av.is_option || av.is_enum || av.is_stride) continue;
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-scalar call arg"); return 0;
                    }
                    cv[cvc++] = (DxVar){ .name = callee->params[ai].name, .sort = ds, .mir_type = callee->params[ai].type };
                    DxNode *nd = arena_alloc(arena, sizeof(*nd)); memset(nd, 0, sizeof(*nd));
                    nd->kind = DX_VAR; nd->is_raw_smt = 1; nd->name = av.sym; nd->sort = ds;
                    if (av.is_scalar_arr) {
                        nd->arr_elems = vir_clone_elems(arena, &av);
                        nd->arr_len = av.array_len;
                    }
                    if (av.is_slice && !av.is_stride && av.slice_base &&
                        strcmp(av.slice_base, "(_ bv0 64)") != 0)
                        nd->arr_base_off = av.slice_base;
                    cs[csc++] = (DxSubst){ .name = callee->params[ai].name, .expr = nd };
                    if ((av.is_slice || av.is_vec) && av.slice_len) {
                        DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                        DxNode *lnd = arena_alloc(arena, sizeof(*lnd)); memset(lnd, 0, sizeof(*lnd));
                        lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = av.slice_len; lnd->sort = ls;
                        cs[csc++] = (DxSubst){ .name = vir_fmt(arena, "%s__len", callee->params[ai].name), .expr = lnd };
                    }
                    if (av.is_struct && av.st) {
                        uint32_t lcur = 0;
                        vir_struct_bind_leaves(arena, mod, av.st, callee->params[ai].name,
                                               &av, &lcur, mode == VIR_ARITH_MATH_INT, cs, &csc);
                        if (callee->params[ai].mode != MIR_MODE_OUT && vir_struct_has_inv(av.st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, av.st, &av, mode, &ipred, err_buf, err_cap)) {
                                free(exp.items); return 0;
                            }
                            if (ipred)
                                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                                       in->line, in->col, VIR_OB_STRUCT_INV, av.st->name, pc,
                                       entry_env, env, ipred, assume);
                        }
                    }
                    if (callee->params[ai].mode != MIR_MODE_OUT && callee->params[ai].refinement_name) {
                        const char *rpred = NULL;
                        if (!vir_build_ref_pred(arena, mod, callee->params[ai].refinement_name,
                                                &av, mode, &rpred, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD,
                               av.width, av.is_signed, in->line, in->col,
                               VIR_OB_REFINEMENT, callee->params[ai].refinement_name, pc,
                               entry_env, env, rpred, assume);
                    }
                }
                const char *call_sig = callee->requires_expr && callee->requires_expr[0]
                    ? vir_fmt(arena, "callee=%s,argc=%u,@requires(%s)", callee->name, callee->param_count, callee->requires_expr)
                    : vir_fmt(arena, "callee=%s,argc=%u", callee->name, callee->param_count);
                if (callee->requires_expr && callee->requires_expr[0]) {
                    DxNode *rn = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, callee->requires_expr, cv, cvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &rn, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, call_sig, pc, entry_env, env,
                           vir_dx_to_str(arena, rn, cs, csc), assume);
                }
                int is_rec = (!is_ghost_proof && vir_is_recursive_edge(mod, fn, callee));
                if (is_rec) {
                    if (!fn_entry_dec_parts || !callee->decreases_expr || !callee->decreases_expr[0]) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: recursive call missing @decreases"); return 0;
                    }
                    const char **cparts = NULL; uint32_t ccnt = 0;
                    if (!vir_split_top_level_commas(arena, callee->decreases_expr, &cparts, &ccnt) ||
                        ccnt != fn_entry_dec_count) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: recursive @decreases arity mismatch"); return 0;
                    }
                    const char **np = arena_alloc(arena, sizeof(*np) * ccnt);
                    for (uint32_t mi = 0; mi < ccnt; ++mi) {
                        DxNode *cdn = NULL; int esc = 0;
                        if (!dx_parse_and_check(arena, mod, cparts[mi], cv, cvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &cdn, NULL, &esc, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        np[mi] = vir_dx_to_measure_str(arena, mode, cdn, cs, csc);
                    }
                    const char *term_pred = vir_lex_term_pred(arena, mode, fn_entry_dec_parts, np, ccnt);
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_TERMINATION, call_sig, pc, entry_env, env,
                           term_pred, assume);
                }
                if (!is_ghost_proof && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    const MirType *dty = fn->locals[in->dst_local].type;
                    uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t ral = 0;
                    const MirStruct *rst = NULL;
                    const MirEnum *ren = NULL;
                    if (vir_struct_info(mod, dty, &rst)) {
                        const char *rsym = vir_fmt(arena, "_cr%u", seq++);
                        uint32_t nl = vir_struct_leaf_count(mod, rst, 0), cur = 0;
                        VirVal rv_s = { .sym = rsym, .is_struct = 1, .st = rst, .st_mod = mod, .valid = 1 };
                        vir_val_alloc_elems(arena, &rv_s, nl);
                        vir_struct_init_leaf_syms(arena, mod, rst, rsym, &rv_s, &cur, mode, NULL, 0);
                        env[in->dst_local] = rv_s;
                        if (vir_struct_has_inv(rst)) assume |= VIR_ASSUME_STRUCT_INV;
                    } else if (vir_array_info(dty, &ral, &w, &s, &b)) {
                        const char *rsym = vir_fmt(arena, "_cr%u", seq++);
                        VirVal av = { .sym = rsym, .width = w, .is_signed = s, .is_bool = b,
                                      .is_array = 1, .is_scalar_arr = (ral <= VIR_SCALAR_ARR_MAX),
                                      .array_len = ral, .valid = 1 };
                        if (av.is_scalar_arr) {
                            vir_val_alloc_elems(arena, &av, (uint32_t)ral);
                            for (uint64_t k = 0; k < ral; ++k)
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", rsym, (unsigned long long)k);
                        }
                        env[in->dst_local] = av;
                    } else if (vir_slice_info(dty, &w, &s, &b) || vir_stride_info(dty, &w, &s, &b) || vir_vec_info(dty, &w, &s, &b)) {
                        int is_v = (dty->kind == MIR_TY_VEC), is_stv = (dty->kind == MIR_TY_STRIDE);
                        const char *rsym = vir_fmt(arena, "_cr%u", seq++);
                        env[in->dst_local] = (VirVal){ .sym = rsym, .width = w, .is_signed = s, .is_bool = b,
                                                       .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                                                       .slice_len = vir_fmt(arena, "%s__len", rsym),
                                                       .slice_base = "(_ bv0 64)",
                                                       .stride_step = is_stv ? vir_fmt(arena, "%s__step", rsym) : NULL,
                                                       .vec_cap = is_v ? vir_fmt(arena, "%s__cap", rsym) : NULL,
                                                       .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                    } else if (vir_enum_info(mod, dty, &ren)) {
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_cr%u", seq++),
                                                       .width = 64, .is_signed = 1, .is_enum = 1, .en = ren, .valid = 1 };
                    } else if (dty && (dty->kind == MIR_TY_RESULT || dty->kind == MIR_TY_OPTION)) {
                        const char *rsym = vir_fmt(arena, "_cr%u", seq++);
                        int is_res = (dty->kind == MIR_TY_RESULT), is_opt = (dty->kind == MIR_TY_OPTION);
                        VirVal rv = { .sym = rsym, .width = 64, .is_signed = 1,
                                      .is_result = is_res, .is_option = is_opt, .valid = 1 };
                        uint32_t ow = 0, ew = 0; int os = 0, ob = 0, es = 0, eb = 0;
                        const MirEnum *oen = NULL, *een = NULL;
                        if (dty->inner && vir_scalar_info_ex(dty->inner, &ow, &os, &ob, NULL)) {
                            rv.res_ok = vir_fmt(arena, "%s__ok", rsym); rv.ok_w = ow; rv.ok_sgn = os; rv.ok_bool = ob;
                        } else if (dty->inner && vir_enum_info(mod, dty->inner, &oen)) {
                            const char *ok_s = vir_fmt(arena, "%s__ok", rsym);
                            VirVal *ov = arena_alloc(arena, sizeof(VirVal));
                            *ov = (VirVal){ .sym = ok_s, .width = 64, .is_signed = 1, .is_enum = 1, .en = oen, .valid = 1 };
                            rv.res_ok = ok_s; rv.ok_w = 64; rv.ok_sgn = 1; rv.ok_val = ov;
                        }
                        if (is_res && dty->error && vir_scalar_info_ex(dty->error, &ew, &es, &eb, NULL)) {
                            rv.res_err = vir_fmt(arena, "%s__err", rsym); rv.err_w = ew; rv.err_sgn = es; rv.err_bool = eb;
                        } else if (is_res && dty->error && vir_enum_info(mod, dty->error, &een)) {
                            const char *er_s = vir_fmt(arena, "%s__err", rsym);
                            VirVal *ev_ = arena_alloc(arena, sizeof(VirVal));
                            *ev_ = (VirVal){ .sym = er_s, .width = 64, .is_signed = 1, .is_enum = 1, .en = een, .valid = 1 };
                            rv.res_err = er_s; rv.err_w = 64; rv.err_sgn = 1; rv.err_val = ev_;
                        }
                        env[in->dst_local] = rv;
                    } else if (vir_scalar_info_ex(dty, &w, &s, &b, &isf)) {
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_cr%u", seq++),
                                                       .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
                        if (!callee->is_extern && !callee->assurance.is_draft && callee->ret_refinement)
                            assume |= VIR_ASSUME_REFINEMENT;
                    } else if (vir_is_opaque_local_ty_mod(mod, dty)) {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                    } else {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: non-scalar call return"); return 0;
                    }
                }
                if (!is_ghost_proof) {
                    for (uint32_t ai = 0; ai < callee->param_count; ++ai) {
                        if (callee->params[ai].mode != MIR_MODE_MUT && callee->params[ai].mode != MIR_MODE_OUT) continue;
                        uint32_t rl = in->args[ai].path.root_local;
                        const char *hv = vir_fmt(arena, "_chv%u", seq++);
                        if (env[rl].is_scalar_arr) {
                            VirVal av = env[rl]; av.sym = hv;
                            vir_val_alloc_elems(arena, &av, (uint32_t)av.array_len);
                            for (uint64_t k = 0; k < av.array_len; ++k)
                                av.elems[k] = vir_fmt(arena, "%s__el%llu", hv, (unsigned long long)k);
                            env[rl] = av;
                            vir_exp_invalidate_slice_deps(env, lc, rl, rl);
                        } else if (env[rl].is_array) {
                            env[rl].sym = hv;
                            vir_exp_invalidate_slice_deps(env, lc, rl, rl);
                        } else if (env[rl].is_slice) {
                            if (env[rl].is_vec) {
                                env[rl].slice_len = vir_fmt(arena, "%s__len", hv);
                                env[rl].vec_cap = vir_fmt(arena, "%s__cap", hv);
                            }
                            env[rl].sym = hv;
                            if (env[rl].slice_src_local != MIR_NO_LOCAL && env[rl].slice_src_local < lc) {
                                uint32_t bl = env[rl].slice_src_local;
                                vir_exp_invalidate_slice_deps(env, lc, bl, rl);
                                if (env[bl].valid && env[bl].is_scalar_arr) {
                                    const char *bhv = vir_fmt(arena, "_s%u", seq++);
                                    VirVal nv = vir_val_clone_elems_copy(arena, &env[bl]);
                                    nv.sym = bhv;
                                    for (uint64_t k = 0; k < nv.array_len; ++k) nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                                    env[bl] = nv;
                                } else if (env[bl].valid && (env[bl].is_array || env[bl].is_slice)) {
                                    env[bl].sym = vir_fmt(arena, "_s%u", seq++);
                                } else {
                                    memset(&env[bl], 0, sizeof(env[bl]));
                                }
                            }
                            vir_exp_invalidate_slice_deps(env, lc, rl, rl);
                        } else if (env[rl].is_struct && env[rl].st) {
                            uint32_t nl = vir_struct_leaf_count(mod, env[rl].st, 0), cur = 0;
                            VirVal sv = env[rl]; sv.sym = hv; sv.st_mod = mod;
                            vir_val_alloc_elems(arena, &sv, nl);
                            vir_struct_init_leaf_syms(arena, mod, sv.st, hv, &sv, &cur, mode, NULL, 0);
                            env[rl] = sv;
                            if (vir_struct_has_inv(sv.st)) assume |= VIR_ASSUME_STRUCT_INV;
                        } else if (env[rl].is_enum || env[rl].is_result || env[rl].is_option) {
                            memset(&env[rl], 0, sizeof(env[rl]));
                        } else {
                            uint32_t w = 0; int s = 0, b = 0, isf = 0;
                            vir_scalar_info_ex(fn->locals[rl].type, &w, &s, &b, &isf);
                            env[rl] = (VirVal){ .sym = hv, .width = w, .is_signed = s, .is_bool = b, .is_float = isf, .valid = 1 };
                            if (!callee->is_extern && !callee->assurance.is_draft && callee->params[ai].refinement_name)
                                assume |= VIR_ASSUME_REFINEMENT;
                        }
                    }
                }
                if ((callee->ensures_expr && callee->ensures_expr[0]) ||
                    (callee->ensures_ok_expr && callee->ensures_ok_expr[0] && !wkyvir_mir_func_may_fault(callee)))
                    assume |= VIR_ASSUME_CALLEE_ENSURES;
            } else if (in->op == MIR_OP_ENUM_CONSTRUCT) {
                const MirType *dt = (in->dst_local < lc) ? fn->locals[in->dst_local].type : NULL;
                const MirEnum *en = NULL;
                if (in->dst_local >= lc || !dt) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum construct"); return 0;
                }
                if (dt->kind == MIR_TY_OPTION) {
                    if (in->variant_index > 1) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad option tag"); return 0; }
                    const char *tag_s = (mode == VIR_ARITH_MATH_INT)
                        ? (in->variant_index == 1 ? "1" : "0")
                        : (in->variant_index == 1 ? "(_ bv1 64)" : "(_ bv0 64)");
                    VirVal ov = { .sym = tag_s, .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
                    if (in->variant_index == 1) {
                        if (in->arg_count != 1 || in->args[0].path.proj_count > 0 ||
                            in->args[0].path.root_local >= lc || !env[in->args[0].path.root_local].valid) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad option some"); return 0;
                        }
                        VirVal pv = vir_val_clone_elems_copy(arena, &env[in->args[0].path.root_local]);
                        VirVal *pvc = arena_alloc(arena, sizeof(VirVal)); *pvc = pv;
                        ov.res_ok = pv.sym; ov.ok_w = pv.width; ov.ok_sgn = pv.is_signed; ov.ok_bool = pv.is_bool;
                        ov.ok_val = pvc;
                    } else if (in->arg_count != 0) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad option none"); return 0;
                    }
                    env[in->dst_local] = ov;
                    continue;
                }
                if (dt->kind == MIR_TY_RESULT) {
                    if (in->variant_index > 1 || in->arg_count != 1 ||
                        in->args[0].path.proj_count > 0 || in->args[0].path.root_local >= lc ||
                        !env[in->args[0].path.root_local].valid) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad result construct"); return 0;
                    }
                    VirVal pv = vir_val_clone_elems_copy(arena, &env[in->args[0].path.root_local]);
                    if (pv.is_result || pv.is_option) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: nested result payload"); return 0;
                    }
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
                    env[in->dst_local] = rv;
                    continue;
                }
                if (vir_enum_info(mod, dt, &en) && in->variant_index < en->variant_count) {
                    const MirEnumVariant *v = &en->variants[in->variant_index];
                    if (in->arg_count != v->payload_count) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum arity"); return 0;
                    }
                    VirVal ev = { .sym = vir_const_str(arena, mode, v->tag, 64, 1),
                                  .width = 64, .is_signed = 1, .is_enum = 1, .en = en, .valid = 1 };
                    if (in->arg_count > 0) {
                        vir_val_alloc_elems(arena, &ev, in->arg_count);
                        for (uint32_t k = 0; k < in->arg_count; ++k) {
                            if (in->args[k].path.proj_count > 0 || in->args[k].path.root_local >= lc ||
                                !env[in->args[k].path.root_local].valid) {
                                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum payload arg"); return 0;
                            }
                            ev.elems[k] = env[in->args[k].path.root_local].sym;
                        }
                    }
                    env[in->dst_local] = ev;
                    continue;
                }
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum type"); return 0;
            } else if (in->op == MIR_OP_ENUM_TAG) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc || !env[in->src_path.root_local].valid ||
                    (!env[in->src_path.root_local].is_result && !env[in->src_path.root_local].is_option &&
                     !env[in->src_path.root_local].is_enum)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum tag"); return 0;
                }
                env[in->dst_local] = (VirVal){ .sym = env[in->src_path.root_local].sym,
                                               .width = 64, .is_signed = 1, .valid = 1 };
            } else if (in->op == MIR_OP_ENUM_PAYLOAD) {
                if (in->dst_local >= lc || !in->has_src_path || in->src_path.proj_count > 0 ||
                    in->src_path.root_local >= lc) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum payload"); return 0;
                }
                VirVal sv = env[in->src_path.root_local];
                if (sv.valid && sv.is_enum && sv.en && in->variant_index < sv.en->variant_count &&
                    in->field_index < sv.en->variants[in->variant_index].payload_count) {
                    const char *ps = vir_val_get_elem(&sv, in->field_index);
                    const MirType *pt = sv.en->variants[in->variant_index].payload_types[in->field_index];
                    const MirEnum *sub_en = NULL;
                    if (vir_enum_info(mod, pt, &sub_en)) {
                        if (!ps) ps = vir_fmt(arena, "_ep%u", seq++);
                        env[in->dst_local] = (VirVal){ .sym = ps, .width = 64, .is_signed = 1,
                                                       .is_enum = 1, .en = sub_en, .valid = 1 };
                        continue;
                    }
                    uint32_t pw = 0; int psgn = 0, pb = 0;
                    if (!vir_scalar_info_ex(pt, &pw, &psgn, &pb, NULL)) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum payload type"); return 0;
                    }
                    if (!ps) ps = vir_fmt(arena, "_ep%u", seq++);
                    env[in->dst_local] = (VirVal){ .sym = ps, .width = pw, .is_signed = psgn, .is_bool = pb, .valid = 1 };
                    continue;
                }
                if (in->variant_index > 1 || !sv.valid || (!sv.is_result && !sv.is_option)) {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad enum payload"); return 0;
                }
                if (in->variant_index == 1 && sv.ok_val)
                    env[in->dst_local] = vir_val_clone_elems_copy(arena, sv.ok_val);
                else if (in->variant_index == 1 && sv.res_ok)
                    env[in->dst_local] = (VirVal){ .sym = sv.res_ok, .width = sv.ok_w,
                                                   .is_signed = sv.ok_sgn, .is_bool = sv.ok_bool, .valid = 1 };
                else if (in->variant_index == 0 && sv.is_result && sv.err_val)
                    env[in->dst_local] = vir_val_clone_elems_copy(arena, sv.err_val);
                else if (in->variant_index == 0 && sv.is_result && sv.res_err)
                    env[in->dst_local] = (VirVal){ .sym = sv.res_err, .width = sv.err_w,
                                                   .is_signed = sv.err_sgn, .is_bool = sv.err_bool, .valid = 1 };
                else {
                    free(exp.items); snprintf(err_buf, err_cap, "vir-indep: missing result payload"); return 0;
                }
            } else if (in->op == MIR_OP_GHOST || in->op == MIR_OP_END_LOAN ||
                       in->op == MIR_OP_ORIGIN_JOIN || in->op == MIR_OP_LINEARIZE ||
                       in->op == MIR_OP_ASSERT || in->op == MIR_OP_ASSUME) {
                if (in->op == MIR_OP_END_LOAN && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    mut_loan[in->dst_local] = 0;
            } else if (in->op == MIR_OP_CONST_STR) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad const str"); return 0; }
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++), .width = 8, .is_signed = 0, .is_bool = 0,
                                               .is_slice = 1, .slice_len = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)in->str_len),
                                               .slice_base = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
            } else if (in->op == MIR_OP_SIZEOF) {
                if (in->dst_local >= lc) { free(exp.items); snprintf(err_buf, err_cap, "vir-indep: bad sizeof"); return 0; }
                uint32_t w = 64; int sgn = 0, ib = 0;
                vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, NULL);
                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                               .width = w ? w : 64, .is_signed = sgn, .is_bool = ib, .valid = 1 };
            } else if (in->op == MIR_OP_FAULT_CREATE) {
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
            } else if (in->op == MIR_OP_FREE) {
                vir_havoc_globals(arena, fn, env, lc, mode, &seq, &aseq, NULL, NULL);
            } else if (in->op == MIR_OP_DROP) {
                if (in->has_src_path &&
                    mir_type_has_impure_destructor(mod, mir_resolve_path_type(mod, fn, &in->src_path))) {
                    vir_havoc_globals(arena, fn, env, lc, mode, &seq, &aseq, NULL, NULL);
                }
            } else if (in->op == MIR_OP_LOCK_ACQUIRE || in->op == MIR_OP_LOCK_RELEASE ||
                       in->op == MIR_OP_ATOMIC_LOAD || in->op == MIR_OP_ATOMIC_STORE ||
                       in->op == MIR_OP_ATOMIC_CAS || in->op == MIR_OP_ATOMIC_RMW ||
                       in->op == MIR_OP_ATOMIC_FENCE || in->op == MIR_OP_ATOMIC_WAIT ||
                       in->op == MIR_OP_ATOMIC_NOTIFY || in->op == MIR_OP_SEND ||
                       in->op == MIR_OP_CHAN_RECV || in->op == MIR_OP_CANCEL_CHECK ||
                       in->op == MIR_OP_REQUEST_CANCEL || in->op == MIR_OP_TASK_SPAWN ||
                       in->op == MIR_OP_TASK_SCOPE_JOIN) {
                if (in->op == MIR_OP_LOCK_RELEASE) {
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                        uint32_t lid = fn->params[pi].local_id;
                        if (lid < lc && env[lid].is_struct && vir_struct_has_inv(env[lid].st)) {
                            const char *ipred = NULL;
                            if (!vir_build_struct_inv_pred(arena, mod, env[lid].st, &env[lid], mode, &ipred, err_buf, err_cap)) {
                                free(exp.items); return 0;
                            }
                            if (ipred)
                                add_ob(arena, &exp, fn, mir_sha, bi, ii + 300u + pi, in->op, MIR_BIN_ADD,
                                       0, 0, in->line, in->col, VIR_OB_STRUCT_INV, env[lid].st->name,
                                       pc, entry_env, env, ipred, assume);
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
                        vir_struct_init_leaf_syms(arena, mod, st, hv, &sv, &cur, mode, NULL, 0);
                        env[li] = sv;
                        if (vir_struct_has_inv(st)) assume |= VIR_ASSUME_STRUCT_INV;
                    } else if (vir_scalar_info_ex(fn->locals[li].type, &w, &sgn, &ib, &isf)) {
                        env[li] = (VirVal){ .sym = vir_fmt(arena, "_shv%u", seq++),
                                            .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    } else {
                        memset(&env[li], 0, sizeof(env[li]));
                        vir_exp_invalidate_slice_deps(env, lc, li, li);
                    }
                }
                if (in->op == MIR_OP_ATOMIC_CAS && in->cas_has_expected_out && in->has_src_path &&
                    in->src_path.root_local < lc) {
                    uint32_t elid = in->src_path.root_local;
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[elid].type, &w, &sgn, &ib, &isf))
                        env[elid] = (VirVal){ .sym = vir_fmt(arena, "_casexp%u", seq++),
                                              .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    else
                        memset(&env[elid], 0, sizeof(env[elid]));
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf))
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_sync%u", seq++),
                                                       .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    else
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                }
            } else if (in->op == MIR_OP_TASK_SCOPE_BEGIN || in->op == MIR_OP_FREEZE ||
                       in->op == MIR_OP_SIMD_SPLAT || in->op == MIR_OP_SIMD_IOTA ||
                       in->op == MIR_OP_SIMD_LOAD || in->op == MIR_OP_SIMD_MASKED_LOAD ||
                       in->op == MIR_OP_SIMD_STORE || in->op == MIR_OP_SIMD_MASKED_STORE ||
                       in->op == MIR_OP_SIMD_BINOP || in->op == MIR_OP_SIMD_CMP ||
                       in->op == MIR_OP_SIMD_UNOP || in->op == MIR_OP_SIMD_SELECT ||
                       in->op == MIR_OP_SIMD_WIDE || in->op == MIR_OP_SIMD_NARROW ||
                       in->op == MIR_OP_SIMD_SHUFFLE || in->op == MIR_OP_SIMD_TBL ||
                       in->op == MIR_OP_SIMD_GATHER || in->op == MIR_OP_SIMD_SCATTER ||
                       in->op == MIR_OP_SIMD_REDUCE || in->op == MIR_OP_SIMD_UNZIP ||
                       in->op == MIR_OP_SIMD_TARGET_INTRIN) {
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
            } else if (in->op == MIR_OP_ALLOC) {
                int is_try = in->callee_name &&
                    (!strcmp(in->callee_name, "try_own") || !strcmp(in->callee_name, "try_heap"));
                const MirType *dmt = (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                                         ? fn->locals[in->dst_local].type : NULL;
                int is_rc = dmt && (dmt->kind == MIR_TY_SHARED || dmt->kind == MIR_TY_ATOMIC_SHARED);
                if (check_no_abort && !fn->assurance.is_abort_on_oom && (!is_try || is_rc)) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES,
                           in->callee_name ? in->callee_name : "alloc",
                           pc, entry_env, env, "false", assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
            } else if (in->op == MIR_OP_FUNC_ADDR) {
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
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_REQUIRES, target->name,
                               pc, entry_env, env, "false", assume);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
            } else if (in->op == MIR_OP_BOX_LAMBDA_NEW) {
                if (in->int_imm > 0 && check_no_abort && !fn->assurance.is_fallible_alloc && !fn->assurance.is_abort_on_oom) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_REQUIRES, "box_lambda_alloc",
                           pc, entry_env, env, "false", assume);
                }
                if (in->has_src_path && in->src_path.root_local < lc) {
                    const MirType *st = fn->locals[in->src_path.root_local].type;
                    if (st && st->kind == MIR_TY_STRUCT) {
                        const MirStruct *ls = mir_find_struct(mod, st->name);
                        if (ls && ls->lambda_has_mut_borrow)
                            vir_exp_invalidate_slice_deps(env, lc, UINT32_MAX, MIR_NO_LOCAL);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc)
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
            } else if (in->op == MIR_OP_FIELD_MOVE) {
                if (in->has_src_path && in->src_path.root_local < lc) {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type)) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, "field_move",
                               pc, entry_env, env, "false", assume);
                    }
                    memset(&env[rl], 0, sizeof(env[rl]));
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                    mut_loan[in->dst_local] = 0;
                }
            } else if ((in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_SUBVIEW) &&
                       !(in->op == MIR_OP_SUBVIEW && in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                         fn->locals[in->dst_local].type && fn->locals[in->dst_local].type->access == MIR_ORIGIN_MUT)) {
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    if (in->has_src_path && in->src_path.proj_count == 0 &&
                        in->src_path.root_local < lc && env[in->src_path.root_local].valid) {
                        env[in->dst_local] = vir_val_clone_elems_copy(arena, &env[in->src_path.root_local]);
                        if (env[in->dst_local].is_slice || env[in->dst_local].is_array) {
                            const VirVal *sv_lr = &env[in->src_path.root_local];
                            env[in->dst_local].slice_src_local =
                                (sv_lr->is_slice && sv_lr->slice_src_local != MIR_NO_LOCAL && sv_lr->slice_src_local < lc)
                                    ? sv_lr->slice_src_local : in->src_path.root_local;
                        }
                    } else {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                    }
                    mut_loan[in->dst_local] = 0;
                }
            } else if (in->op == MIR_OP_LOAN_MUT || in->op == MIR_OP_SUBVIEW) {
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_STRUCT_INV, "loan_mut_origin",
                           pc, entry_env, env, "false", assume);
                    for (uint32_t li = 0; li < lc; ++li) memset(&env[li], 0, sizeof(env[li]));
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        mut_loan[in->dst_local] = 1;
                    }
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, "loan_mut_alias",
                               pc, entry_env, env, "false", assume);
                    }
                    const char *mlen = (env[rl].valid && env[rl].is_slice) ? env[rl].slice_len
                        : (env[rl].valid && env[rl].is_array
                           ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)env[rl].array_len) : NULL);
                    if (env[rl].valid && env[rl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[rl]);
                        nv.sym = hv;
                        for (uint64_t k = 0; k < nv.array_len; ++k)
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[rl] = nv;
                    } else if (env[rl].valid && env[rl].is_array) {
                        env[rl].sym = vir_fmt(arena, "_s%u", seq++);
                    } else {
                        memset(&env[rl], 0, sizeof(env[rl]));
                    }
                    vir_exp_invalidate_slice_deps(env, lc, rl, in->dst_local);
                    if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        if (mlen && fn->locals[in->dst_local].type &&
                            fn->locals[in->dst_local].type->kind == MIR_TY_VIEW_SLICE) {
                            uint32_t ew = 0; int es = 0, eb = 0;
                            if (vir_slice_info(fn->locals[in->dst_local].type, &ew, &es, &eb)) {
                                env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_s%u", seq++),
                                                               .width = ew, .is_signed = es, .is_bool = eb,
                                                               .is_slice = 1, .slice_len = mlen,
                                                               .slice_base = "(_ bv0 64)", .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                            }
                        }
                        mut_loan[in->dst_local] = 1;
                    }
                }
            } else if (in->op == MIR_OP_MUT_PAIR) {
                if (!in->has_src_path || in->src_path.root_local >= lc) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                           in->line, in->col, VIR_OB_STRUCT_INV, "mut_pair_origin",
                           pc, entry_env, env, "false", assume);
                    for (uint32_t li = 0; li < lc; ++li) memset(&env[li], 0, sizeof(env[li]));
                } else {
                    uint32_t rl = in->src_path.root_local;
                    if (fn->locals[rl].is_global || mir_type_has_inv(mod, fn->locals[rl].type) || mut_loan[rl]) {
                        add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 0, 0,
                               in->line, in->col, VIR_OB_STRUCT_INV, "mut_pair_alias",
                               pc, entry_env, env, "false", assume);
                    }
                    if (env[rl].valid && env[rl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal nv = vir_val_clone_elems_copy(arena, &env[rl]);
                        nv.sym = hv;
                        for (uint64_t k = 0; k < nv.array_len; ++k)
                            nv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[rl] = nv;
                    } else if (env[rl].valid && env[rl].is_array) {
                        env[rl].sym = vir_fmt(arena, "_s%u", seq++);
                    } else {
                        memset(&env[rl], 0, sizeof(env[rl]));
                    }
                    vir_exp_invalidate_slice_deps(env, lc, rl, in->dst_local);
                }
                if (check_no_abort && in->has_src2_path) {
                    uint32_t il = in->src2_path.root_local, jl = (uint32_t)in->int_imm;
                    const char *pred = "false";
                    if (il < lc && jl < lc && env[il].valid && env[jl].valid) {
                        const char *js = vir_bv_coerce(arena, &env[jl], env[il].width, env[il].is_bool);
                        if (js) pred = vir_fmt(arena, "(distinct %s %s)", env[il].sym, js);
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, "mut_pair_disjoint",
                           pc, entry_env, env, pred, assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                    mut_loan[in->dst_local] = 1;
                }
            } else if (in->op == MIR_OP_RANGE_GUARD) {
                const char *test = "false";
                if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                    env[in->src_path.root_local].valid) {
                    VirVal sv = env[in->src_path.root_local];
                    if (in->int_imm & MIR_SLICE_UTF8) {
                        const char *len = sv.is_slice ? sv.slice_len
                            : (sv.is_array ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len) : NULL);
                        const char *idx = in->has_src2_path ? vir_slice_endpoint64(arena, env, lc, &in->src2_path) : NULL;
                        const char *bytes = (sv.is_slice && sv.width == 8 && !sv.is_bool) ? sv.sym : NULL;
                        test = (len && idx) ? vir_utf8_boundary_pred(arena, bytes, idx, len) : "false";
                    } else if (sv.is_bool) {
                        test = sv.sym;
                    }
                }
                add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 1, 0,
                       in->line, in->col, VIR_OB_BOUNDS, "range_guard",
                       pc, entry_env, env, test, assume);
            } else if (in->op == MIR_OP_SLICE_SPLIT) {
                unsigned flags = (unsigned)in->int_imm;
                int optional = (flags & MIR_SLICE_OPTION) != 0;
                int tuple_out = optional || (flags & MIR_SLICE_TUPLE) != 0;
                const char *base = NULL, *arr_s = NULL, *src_base = "(_ bv0 64)";
                uint32_t ew = 8; int es = 0, eb = 0;
                if (in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                    env[in->src_path.root_local].valid) {
                    VirVal sv = env[in->src_path.root_local];
                    if (sv.is_slice && !sv.is_opaque_elem) {
                        base = sv.slice_len; arr_s = sv.sym; src_base = sv.slice_base ? sv.slice_base : "(_ bv0 64)";
                        ew = sv.width; es = sv.is_signed; eb = sv.is_bool;
                    } else if (sv.is_array) {
                        base = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)sv.array_len);
                        arr_s = sv.is_scalar_arr
                            ? vir_materialize_scalar_arr(arena, &sv, &seq, &aseq, NULL, NULL)
                            : sv.sym;
                        ew = sv.width; es = sv.is_signed; eb = sv.is_bool;
                    }
                }
                const char *offset = in->has_src2_path ? vir_slice_endpoint64(arena, env, lc, &in->src2_path) : NULL;
                const char *point = NULL, *rest = NULL, *bounds = "false";
                if (base && offset) {
                    point = (flags & MIR_SLICE_START_FROM_END)
                        ? vir_fmt(arena, "(bvsub %s %s)", base, offset) : offset;
                    rest = vir_fmt(arena, "(bvsub %s %s)", base, point);
                    bounds = vir_fmt(arena, "(bvule %s %s)", offset, base);
                    if (flags & MIR_SLICE_UTF8) {
                        const char *bytes = (ew == 8 && !eb) ? arr_s : NULL;
                        bounds = vir_fmt(arena, "(and %s %s)", bounds, vir_utf8_boundary_pred(arena, bytes, point, base));
                    }
                }
                if (!optional) {
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, "slice_split",
                           pc, entry_env, env, bounds, assume);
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
                    if (env[srl].valid && env[srl].is_scalar_arr) {
                        const char *hv = vir_fmt(arena, "_s%u", seq++);
                        VirVal bnv = vir_val_clone_elems_copy(arena, &env[srl]);
                        bnv.sym = hv;
                        for (uint64_t k = 0; k < bnv.array_len; ++k)
                            bnv.elems[k] = vir_fmt(arena, "_ae%u", aseq++);
                        env[srl] = bnv;
                    } else if (env[srl].valid && (env[srl].is_array || env[srl].is_slice) && !env[srl].is_opaque_elem) {
                        env[srl].sym = vir_fmt(arena, "_s%u", seq++);
                    } else {
                        memset(&env[srl], 0, sizeof(env[srl]));
                    }
                    vir_exp_invalidate_slice_deps(env, lc, srl, MIR_NO_LOCAL);
                }
                if (optional) {
                    if (in->dst_local < lc) {
                        VirVal ov = { .sym = vir_fmt(arena, "_s%u", seq++),
                                      .width = 64, .is_signed = 1, .is_option = 1, .valid = 1 };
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
                        env[in->dst_local] = ov;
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
                            env[in->dst_local] = tv;
                        } else {
                            memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                        }
                    }
                } else {
                    const char *r_base = (arr_s && point)
                        ? (strcmp(src_base, "(_ bv0 64)") != 0 ? vir_fmt(arena, "(bvadd %s %s)", src_base, point) : point)
                        : NULL;
                    if (in->dst_local < lc) {
                        if (arr_s && point)
                            env[in->dst_local] = (VirVal){ .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                                           .is_slice = 1, .slice_len = point, .slice_base = src_base,
                                                           .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                                           .valid = 1 };
                        else
                            memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                    }
                    if (in->has_dst_path && in->dst_path.root_local < lc) {
                        if (arr_s && rest && r_base)
                            env[in->dst_path.root_local] = (VirVal){ .sym = arr_s, .width = ew, .is_signed = es, .is_bool = eb,
                                                                     .is_slice = 1, .slice_len = rest, .slice_base = r_base,
                                                                     .slice_src_local = is_mut_split ? MIR_NO_LOCAL : in->src_path.root_local,
                                                                     .valid = 1 };
                        else
                            memset(&env[in->dst_path.root_local], 0, sizeof(env[in->dst_path.root_local]));
                    }
                }
            } else if (in->op == MIR_OP_INTRINSIC) {
                if (in->callee_name &&
                    (!strcmp(in->callee_name, "min") || !strcmp(in->callee_name, "max")) &&
                    in->arg_count >= 1) {
                    uint32_t sl = in->args[0].path.root_local;
                    const char *slen = (sl < lc && env[sl].valid && env[sl].is_slice) ? env[sl].slice_len
                        : ((sl < lc && env[sl].valid && env[sl].is_array)
                           ? vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)env[sl].array_len) : NULL);
                    const char *non_empty = slen ? vir_fmt(arena, "(bvugt %s (_ bv0 64))", slen) : "false";
                    add_ob(arena, &exp, fn, mir_sha, bi, ii, in->op, MIR_BIN_ADD, 64, 0,
                           in->line, in->col, VIR_OB_BOUNDS, "intrinsic_minmax_nonempty",
                           pc, entry_env, env, non_empty, assume);
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf))
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_u%u", seq++),
                                                       .width = w, .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    else
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                }
            } else if (in->op == MIR_OP_CALL_INDIRECT || in->op == MIR_OP_BOX_LAMBDA_CALL) {
                if (check_no_abort || fn->assurance.is_total || mod->verify_all) {
                    free(exp.items);
                    snprintf(err_buf, err_cap, "vir-indep: indirect/boxed-lambda call unverified (use --emit-lean-model)");
                    return 0;
                }
                for (uint32_t li = 0; li < lc; ++li)
                    if (fn->locals[li].is_global) memset(&env[li], 0, sizeof(env[li]));
                for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                    if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                        in->args[ai].path.root_local < lc) {
                        memset(&env[in->args[ai].path.root_local], 0, sizeof(env[in->args[ai].path.root_local]));
                        vir_exp_invalidate_slice_deps(env, lc, in->args[ai].path.root_local, in->args[ai].path.root_local);
                    }
                }
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    uint32_t w = 0; int sgn = 0, ib = 0, isf = 0;
                    if (vir_scalar_info_ex(fn->locals[in->dst_local].type, &w, &sgn, &ib, &isf))
                        env[in->dst_local] = (VirVal){ .sym = vir_fmt(arena, "_ic%u", seq++), .width = w,
                                                       .is_signed = sgn, .is_bool = ib, .is_float = isf, .valid = 1 };
                    else
                        memset(&env[in->dst_local], 0, sizeof(env[in->dst_local]));
                }
            } else {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unsupported opcode %d", (int)in->op); return 0;
            }
        }

        const MirTerm *t = &blk->term;
        if (t->kind == MIR_TERM_RET) {
            int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
            if (has_ret && fn->locals[t->ret_path.root_local].is_ghost) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: ghost return"); return 0;
            }
            if (has_ret && fn->ret_refinement) {
                const char *rpred = NULL;
                if (!vir_build_ref_pred(arena, mod, fn->ret_refinement, &env[t->ret_path.root_local],
                                        mode, &rpred, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 200u, MIR_OP_NOP, MIR_BIN_ADD,
                       env[t->ret_path.root_local].width, env[t->ret_path.root_local].is_signed,
                       t->line, t->col, VIR_OB_REFINEMENT, fn->ret_refinement, pc, entry_env, env,
                       rpred, assume);
            }
            if (has_ret && env[t->ret_path.root_local].is_struct && vir_struct_has_inv(env[t->ret_path.root_local].st)) {
                const char *ipred = NULL;
                if (!vir_build_struct_inv_pred(arena, mod, env[t->ret_path.root_local].st,
                                               &env[t->ret_path.root_local], mode, &ipred, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                if (ipred)
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 201u, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[t->ret_path.root_local].st->name,
                           pc, entry_env, env, ipred, assume);
            }
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && env[lid].is_struct && vir_struct_has_inv(env[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[lid].st, &env[lid], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[lid].st->name,
                               pc, entry_env, env, ipred, assume);
                }
            }
            if (fn->ensures_expr && fn->ensures_expr[0]) {
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                const char *rsym = vr ? env[t->ret_path.root_local].sym : NULL;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_env, 0, rsym, vr,
                                        vr ? &env[t->ret_path.root_local] : NULL, NULL,
                                        post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens = (fn->contracts_ast_mode == (mode == VIR_ARITH_MATH_INT) && fn->ens_ast)
                                  ? fn->ens_ast : NULL;
                int esc_err = 0;
                if (!ens && !dx_parse_and_check(arena, mod, fn->ensures_expr, ev, evc,
                                                mode == VIR_ARITH_MATH_INT, 0, 1, &ens, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                DxDefinedOb *edefs = NULL; uint32_t edcnt = 0;
                dx_collect_definedness(arena, ens, "v_", es, esc, "true", &edefs, &edcnt);
                for (uint32_t di = 0; di < edcnt; ++di) {
                    VirObKind dk = !strcmp(edefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(edefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(edefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, edefs[di].guard_smt);
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 100u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "ens_def=%u", di),
                           gpc, entry_env, env, edefs[di].smt_pred, assume);
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_NOP, MIR_BIN_ADD,
                       vr ? env[t->ret_path.root_local].width : 0,
                       vr ? env[t->ret_path.root_local].is_signed : 0,
                       t->line, t->col, VIR_OB_ENSURES, vr ? vir_fmt(arena, "ret=%s", rsym) : "ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens, es, esc), assume);
            }
            if (fn->ensures_ok_expr && fn->ensures_ok_expr[0]) {
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                int is_res_r = (vr && env[t->ret_path.root_local].is_result);
                int provably_err = is_res_r && env[t->ret_path.root_local].sym &&
                                   (!strcmp(env[t->ret_path.root_local].sym, "0") ||
                                    !strcmp(env[t->ret_path.root_local].sym, "(_ bv0 64)"));
                if (is_res_r && !env[t->ret_path.root_local].res_ok && !provably_err) {
                    free(exp.items);
                    snprintf(err_buf, err_cap, "vir-indep: merged non-scalar result<T, E> lacks ok payload");
                    return 0;
                }
                if (provably_err && !env[t->ret_path.root_local].res_ok) {
                    /* Guaranteed err(...) return; skip @ensures_ok. */
                } else {
                    const char *rsym = is_res_r ? env[t->ret_path.root_local].res_ok
                                                : (vr ? env[t->ret_path.root_local].sym : NULL);
                    const char *use_pc = is_res_r
                        ? vir_fmt(arena, "(and %s (= %s %s))", pc, env[t->ret_path.root_local].sym,
                                  mode == VIR_ARITH_MATH_INT ? "1" : "(_ bv1 64)")
                        : pc;
                    const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                        post_syms[pi] = NULL;
                        if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                            fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                            post_syms[pi] = env[fn->params[pi].local_id].sym;
                    }
                    DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                    const VirVal *rval_p = is_res_r ? env[t->ret_path.root_local].ok_val
                                                    : (vr ? &env[t->ret_path.root_local] : NULL);
                    build_env_subst_res_val(arena, fn, entry_env, 0, rsym, vr, rval_p, NULL,
                                            post_syms, env, mode, &ev, &evc, &es, &esc);
                    DxNode *ens_ok = NULL; int esc_err = 0;
                    if (!dx_parse_and_check(arena, mod, fn->ensures_ok_expr, ev, evc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ens_ok, NULL, &esc_err, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    DxDefinedOb *okdefs = NULL; uint32_t okdc = 0;
                    dx_collect_definedness(arena, ens_ok, "v_", es, esc, "true", &okdefs, &okdc);
                    for (uint32_t di = 0; di < okdc; ++di) {
                        VirObKind dk = !strcmp(okdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                     : (!strcmp(okdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                        const char *gpc = (!strcmp(okdefs[di].guard_smt, "true"))
                                              ? use_pc : vir_fmt(arena, "(and %s %s)", use_pc, okdefs[di].guard_smt);
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 120u + di, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, dk, vir_fmt(arena, "ok_def=%u", di),
                               gpc, entry_env, env, okdefs[di].smt_pred, assume);
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 1u, MIR_OP_NOP, MIR_BIN_ADD,
                           is_res_r ? env[t->ret_path.root_local].ok_w : (vr ? env[t->ret_path.root_local].width : 0),
                           is_res_r ? env[t->ret_path.root_local].ok_sgn : (vr ? env[t->ret_path.root_local].is_signed : 0),
                           t->line, t->col, VIR_OB_ENSURES, vr ? vir_fmt(arena, "ok_ret=%s", rsym) : "ok_ret=void",
                           use_pc, entry_env, env, vir_dx_to_str(arena, ens_ok, es, esc), assume);
                }
            }
            if (has_ret && env[t->ret_path.root_local].is_result &&
                env[t->ret_path.root_local].res_err &&
                fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                VirVal rv = env[t->ret_path.root_local];
                const char *use_pc = vir_fmt(arena, "(and %s (= %s %s))", pc, rv.sym,
                                             mode == VIR_ARITH_MATH_INT ? "0" : "(_ bv0 64)");
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res_val(arena, fn, entry_env, 0, rv.res_err, 1, rv.err_val,
                                        (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                        post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                DxDefinedOb *erdefs = NULL; uint32_t erdc = 0;
                dx_collect_definedness(arena, ens_err, "v_", es, esc, "true", &erdefs, &erdc);
                for (uint32_t di = 0; di < erdc; ++di) {
                    VirObKind dk = !strcmp(erdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(erdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(erdefs[di].guard_smt, "true"))
                                          ? use_pc : vir_fmt(arena, "(and %s %s)", use_pc, erdefs[di].guard_smt);
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 140u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "err_def=%u", di),
                           gpc, entry_env, env, erdefs[di].smt_pred, assume);
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 2u, MIR_OP_NOP, MIR_BIN_ADD,
                       rv.err_w, rv.err_sgn, t->line, t->col, VIR_OB_FAULT_ENSURES,
                       vir_fmt(arena, "err_ret=%s", rv.res_err), use_pc, entry_env, env,
                       vir_dx_to_str(arena, ens_err, es, esc), assume);
            }
        } else if (t->kind == MIR_TERM_FAULT_RET) {
            for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                if (fn->params[pi].mode != MIR_MODE_MUT && fn->params[pi].mode != MIR_MODE_OUT) continue;
                uint32_t lid = fn->params[pi].local_id;
                if (lid < lc && env[lid].is_struct && vir_struct_has_inv(env[lid].st)) {
                    const char *ipred = NULL;
                    if (!vir_build_struct_inv_pred(arena, mod, env[lid].st, &env[lid], mode, &ipred, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    if (ipred)
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 210u + pi, MIR_OP_NOP, MIR_BIN_ADD,
                               0, 0, t->line, t->col, VIR_OB_STRUCT_INV, env[lid].st->name,
                               pc, entry_env, env, ipred, assume);
                }
            }
            if (fn->assurance.is_strong_fault_rollback) {
                uint32_t rb_ii = blk->inst_count + 1000u;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    if (fn->params[pi].mode != MIR_MODE_MUT) continue;
                    uint32_t lid = fn->params[pi].local_id;
                    if (lid >= lc || !entry_env[lid].valid || !env[lid].valid) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: unmodeled rollback"); return 0;
                    }
                    if (env[lid].is_struct && env[lid].st) {
                        if (!vir_struct_all_fields_valid(&env[lid])) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: uninitialized rollback field"); return 0;
                        }
                        for (uint32_t fi = 0; fi < env[lid].elem_count; ++fi) {
                            const char *rb_fn = (env[lid].elem_count == env[lid].st->field_count && env[lid].st->fields[fi].name)
                                ? vir_fmt(arena, "rollback=%s.%s", fn->params[pi].name, env[lid].st->fields[fi].name)
                                : vir_fmt(arena, "rollback=%s.leaf%u", fn->params[pi].name, fi);
                            add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   0, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   rb_fn,
                                   pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", vir_val_get_elem(&env[lid], fi), vir_val_get_elem(&entry_env[lid], fi)), assume);
                        }
                    } else if (env[lid].is_scalar_arr) {
                        for (uint64_t k = 0; k < env[lid].array_len; ++k) {
                            add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   env[lid].width, env[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s[%llu]", fn->params[pi].name, (unsigned long long)k),
                                   pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", vir_val_get_elem(&env[lid], (uint32_t)k), vir_val_get_elem(&entry_env[lid], (uint32_t)k)), assume);
                        }
                    } else if (env[lid].is_slice) {
                        add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                               env[lid].width, env[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_env, env,
                               vir_fmt(arena, "(= %s %s)", env[lid].sym, entry_env[lid].sym), assume);
                        if (env[lid].slice_len && entry_env[lid].slice_len)
                            add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.len", fn->params[pi].name), pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", env[lid].slice_len, entry_env[lid].slice_len), assume);
                        if (env[lid].slice_base && entry_env[lid].slice_base)
                            add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.base", fn->params[pi].name), pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", env[lid].slice_base, entry_env[lid].slice_base), assume);
                        if (env[lid].is_vec && env[lid].vec_cap && entry_env[lid].vec_cap)
                            add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                                   64, 0, t->line, t->col, VIR_OB_FAULT_ENSURES,
                                   vir_fmt(arena, "rollback=%s.cap", fn->params[pi].name), pc, entry_env, env,
                                   vir_fmt(arena, "(= %s %s)", env[lid].vec_cap, entry_env[lid].vec_cap), assume);
                    } else {
                        add_ob(arena, &exp, fn, mir_sha, bi, rb_ii++, MIR_OP_NOP, MIR_BIN_ADD,
                               env[lid].width, env[lid].is_signed, t->line, t->col, VIR_OB_FAULT_ENSURES,
                               vir_fmt(arena, "rollback=%s", fn->params[pi].name), pc, entry_env, env,
                               vir_fmt(arena, "(= %s %s)", env[lid].sym, entry_env[lid].sym), assume);
                    }
                }
            }
            if (fn->ensures_err_expr && fn->ensures_err_expr[0]) {
                int has_ret = (t->has_ret_path && t->ret_path.proj_count == 0 && t->ret_path.root_local < lc);
                int vr = (has_ret && env[t->ret_path.root_local].valid);
                int is_res_r = (vr && env[t->ret_path.root_local].is_result);
                const char *rsym = is_res_r ? env[t->ret_path.root_local].res_err
                                            : (vr ? env[t->ret_path.root_local].sym : NULL);
                if (is_res_r && !rsym) vr = 0;
                const char **post_syms = fn->param_count ? arena_alloc(arena, sizeof(const char *) * fn->param_count) : NULL;
                for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
                    post_syms[pi] = NULL;
                    if ((fn->params[pi].mode == MIR_MODE_MUT || fn->params[pi].mode == MIR_MODE_OUT) &&
                        fn->params[pi].local_id < lc && env[fn->params[pi].local_id].valid)
                        post_syms[pi] = env[fn->params[pi].local_id].sym;
                }
                DxVar *ev = NULL; DxSubst *es = NULL; uint32_t evc = 0, esc = 0;
                build_env_subst_res(arena, fn, entry_env, 0, rsym, vr,
                                    (fn->ret_type && fn->ret_type->kind == MIR_TY_RESULT) ? fn->ret_type->error : NULL,
                                    post_syms, env, mode, &ev, &evc, &es, &esc);
                DxNode *ens_err = NULL; int esc_err = 0;
                if (!dx_parse_and_check(arena, mod, fn->ensures_err_expr, ev, evc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ens_err, NULL, &esc_err, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                DxDefinedOb *erdefs = NULL; uint32_t erdc = 0;
                dx_collect_definedness(arena, ens_err, "v_", es, esc, "true", &erdefs, &erdc);
                for (uint32_t di = 0; di < erdc; ++di) {
                    VirObKind dk = !strcmp(erdefs[di].kind, "shift") ? VIR_OB_SHIFT_OOB
                                 : (!strcmp(erdefs[di].kind, "bounds") ? VIR_OB_BOUNDS : VIR_OB_DIV0);
                    const char *gpc = (!strcmp(erdefs[di].guard_smt, "true"))
                                          ? pc : vir_fmt(arena, "(and %s %s)", pc, erdefs[di].guard_smt);
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 140u + di, MIR_OP_NOP, MIR_BIN_ADD,
                           0, 0, t->line, t->col, dk, vir_fmt(arena, "err_def=%u", di),
                           gpc, entry_env, env, erdefs[di].smt_pred, assume);
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count + 50000u, MIR_OP_NOP, MIR_BIN_ADD,
                       is_res_r ? env[t->ret_path.root_local].err_w : (vr ? env[t->ret_path.root_local].width : 0),
                       is_res_r ? env[t->ret_path.root_local].err_sgn : (vr ? env[t->ret_path.root_local].is_signed : 0),
                       t->line, t->col, VIR_OB_FAULT_ENSURES, vr ? vir_fmt(arena, "err_ret=%s", rsym) : "err_ret=void",
                       pc, entry_env, env, vir_dx_to_str(arena, ens_err, es, esc), assume);
            }
        } else if (t->kind == MIR_TERM_BR && t->target < nb) {
            int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, t->target);
            if (be_li >= 0) {
                VirLoop *blp = &loops[be_li];
                DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                build_env_subst_loop(arena, fn, env, blp, mode, &bv, &bvc, &bs, &bsc);
                DxNode *ib_ = NULL; int esc = 0;
                if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                        mode == VIR_ARITH_MATH_INT, 0, 1, &ib_, NULL, &esc, err_buf, err_cap)) {
                    free(exp.items); return 0;
                }
                add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                       t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, pc,
                       entry_env, env, vir_dx_to_str(arena, ib_, bs, bsc), assume);
                if (blp->dec_checked && blp->dec_expr && blp->entry_dec_parts) {
                    const char **lparts = NULL; uint32_t ldc = 0;
                    if (!vir_split_top_level_commas(arena, blp->dec_expr, &lparts, &ldc) || ldc != blp->entry_dec_count) {
                        free(exp.items); snprintf(err_buf, err_cap, "vir-indep: loop @decreases arity mismatch"); return 0;
                    }
                    const char **np = arena_alloc(arena, sizeof(*np) * ldc);
                    for (uint32_t mi = 0; mi < ldc; ++mi) {
                        DxNode *dn = NULL;
                        if (!dx_parse_and_check(arena, mod, lparts[mi], bv, bvc,
                                                mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                            free(exp.items); return 0;
                        }
                        np[mi] = vir_dx_to_measure_str_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, dn, bs, bsc);
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                           t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, pc,
                           entry_env, env, vir_lex_term_pred_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, blp->entry_dec_parts, np, ldc), assume);
                }
            } else {
                push_vir_edge(arena, preds, pcnt, pcap, t->target, bi, pc, assume, lc, env);
            }
        } else if (t->kind == MIR_TERM_COND_BR && t->cond_local < lc && env[t->cond_local].valid) {
            if (fn->locals[t->cond_local].is_ghost) {
                free(exp.items); snprintf(err_buf, err_cap, "vir-indep: ghost branch"); return 0;
            }
            const char *tpc = vir_fmt(arena, "_e%u", seq++);
            const char *epc = vir_fmt(arena, "_e%u", seq++);
            const char *conds[2] = { tpc, epc };
            uint32_t tgts[2] = { t->target, t->else_target };
            for (int k = 0; k < 2; ++k) {
                uint32_t d = tgts[k];
                if (d >= nb) continue;
                int be_li = wkyvir_find_backedge_loop(loops, lcnt, bi, d);
                if (be_li >= 0) {
                    VirLoop *blp = &loops[be_li];
                    DxVar *bv = NULL; DxSubst *bs = NULL; uint32_t bvc = 0, bsc = 0;
                    build_env_subst_loop(arena, fn, env, blp, mode, &bv, &bvc, &bs, &bsc);
                    DxNode *ib_ = NULL; int esc = 0;
                    if (!dx_parse_and_check(arena, mod, blp->inv_expr, bv, bvc,
                                            mode == VIR_ARITH_MATH_INT, 0, 1, &ib_, NULL, &esc, err_buf, err_cap)) {
                        free(exp.items); return 0;
                    }
                    add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_ADD, 0, 0,
                           t->line, t->col, VIR_OB_INV_PRESERVE, blp->inv_expr, conds[k],
                           entry_env, env, vir_dx_to_str(arena, ib_, bs, bsc), assume | VIR_ASSUME_BRANCH_COND);
                    if (blp->dec_checked && blp->dec_expr && blp->entry_dec_parts) {
                        const char **lparts = NULL; uint32_t ldc = 0;
                        if (!vir_split_top_level_commas(arena, blp->dec_expr, &lparts, &ldc) || ldc != blp->entry_dec_count) {
                            free(exp.items); snprintf(err_buf, err_cap, "vir-indep: loop @decreases arity mismatch"); return 0;
                        }
                        const char **np = arena_alloc(arena, sizeof(*np) * ldc);
                        for (uint32_t mi = 0; mi < ldc; ++mi) {
                            DxNode *dn = NULL;
                            if (!dx_parse_and_check(arena, mod, lparts[mi], bv, bvc,
                                                    mode == VIR_ARITH_MATH_INT, 0, 0, &dn, NULL, &esc, err_buf, err_cap)) {
                                free(exp.items); return 0;
                            }
                            np[mi] = vir_dx_to_measure_str_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, dn, bs, bsc);
                        }
                        add_ob(arena, &exp, fn, mir_sha, bi, blk->inst_count, MIR_OP_ASSERT, MIR_BIN_SUB, 0, 0,
                               t->line, t->col, VIR_OB_TERMINATION, blp->dec_expr, conds[k],
                               entry_env, env, vir_lex_term_pred_w(arena, mode, blp->dec_w ? blp->dec_w : 66u, blp->entry_dec_parts, np, ldc), assume | VIR_ASSUME_BRANCH_COND);
                    }
                } else {
                    push_vir_edge(arena, preds, pcnt, pcap, d, bi, conds[k], assume | VIR_ASSUME_BRANCH_COND, lc, env);
                }
            }
        }
    }

    *expected_out = arena_alloc(arena, sizeof(VirObligation) * (exp.count ? exp.count : 1));
    if (exp.count) memcpy(*expected_out, exp.items, sizeof(VirObligation) * exp.count);
    *count_out = exp.count;
    free(exp.items);
    return 1;
}

