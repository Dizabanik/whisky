#include "vir_internal.h"


const char *vir_ob_kind_name(VirObKind k) {
    switch (k) {
    case VIR_OB_OVERFLOW:      return "overflow";
    case VIR_OB_UNDERFLOW:     return "underflow";
    case VIR_OB_DIV0:          return "div0";
    case VIR_OB_INT_MIN_DIV:   return "int_min_div";
    case VIR_OB_SHIFT_OOB:     return "shift_oob";
    case VIR_OB_CAST_RANGE:    return "cast_range";
    case VIR_OB_ENSURES:       return "ensures";
    case VIR_OB_FAULT_ENSURES: return "fault_ensures";
    case VIR_OB_REQUIRES:      return "requires";
    case VIR_OB_INV_INIT:      return "inv_init";
    case VIR_OB_INV_PRESERVE:  return "inv_preserve";
    case VIR_OB_TERMINATION:   return "termination";
    case VIR_OB_BOUNDS:        return "bounds";
    case VIR_OB_DEPTH:         return "max_depth";
    case VIR_OB_REFINEMENT:    return "refinement";
    case VIR_OB_STRUCT_INV:    return "struct_inv";
    }
    return "unknown";
}

const char *vir_validate_status_name(VirValidateStatus st) {
    switch (st) {
    case VIR_VAL_OK:                    return "ok";
    case VIR_VAL_MISSING_OB:            return "missing_obligation";
    case VIR_VAL_DUPLICATE_OB:          return "duplicate_obligation";
    case VIR_VAL_SUBSTITUTED_OB:        return "substituted_obligation";
    case VIR_VAL_PREDICATE_MISMATCH:    return "predicate_mismatch";
    case VIR_VAL_PATH_COND_MISMATCH:    return "path_cond_mismatch";
    case VIR_VAL_STATE_MISMATCH:        return "state_mismatch";
    case VIR_VAL_UNAPPROVED_ASSUMPTION: return "unapproved_assumption";
    case VIR_VAL_STALE_EVIDENCE:        return "stale_evidence";
    case VIR_VAL_UNRESOLVED_OB:         return "unresolved_obligation";
    }
    return "unknown";
}

char *vir_fmt(Arena *arena, const char *fmt, ...) {
    char stack[512];
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(stack, sizeof(stack), fmt, ap);
    va_end(ap);
    if (n < 0) { va_end(ap2); return arena_strdup(arena, ""); }
    if ((size_t)n < sizeof(stack)) { va_end(ap2); return arena_strdup(arena, stack); }
    char *buf = arena_alloc(arena, (size_t)n + 1);
    vsnprintf(buf, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return buf;
}

int wkyvir_mir_func_may_fault(const MirFunc *fn) {
    if (!fn || fn->is_extern) return 1;
    if (fn->ret_type && (fn->ret_type->kind == MIR_TY_RESULT || fn->ret_type->kind == MIR_TY_FAULT))
        return 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi)
        if (fn->blocks[bi].term.kind == MIR_TERM_FAULT_RET) return 1;
    return 0;
}

int vir_scalar_info_ex(const MirType *ty, uint32_t *width_out, int *signed_out,
                              int *is_bool_out, int *is_float_out) {
    if (!ty) return 0;
    if (is_bool_out) *is_bool_out = 0;
    if (is_float_out) *is_float_out = 0;
    switch (ty->kind) {
    case MIR_TY_BOOL:
        if (width_out) *width_out = 1;
        if (signed_out) *signed_out = 0;
        if (is_bool_out) *is_bool_out = 1;
        return 1;
    case MIR_TY_I8:   if (width_out) *width_out = 8;  if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_I128: if (width_out) *width_out = 128; if (signed_out) *signed_out = 1; return 1;
    case MIR_TY_U8:
    case MIR_TY_CHAR: if (width_out) *width_out = 8;  if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U16:  if (width_out) *width_out = 16; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U32:  if (width_out) *width_out = 32; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U64:  if (width_out) *width_out = 64; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_U128: if (width_out) *width_out = 128; if (signed_out) *signed_out = 0; return 1;
    case MIR_TY_F16:
    case MIR_TY_BF16:
        if (width_out) *width_out = 16;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    case MIR_TY_F32:
        if (width_out) *width_out = 32;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    case MIR_TY_F64:
        if (width_out) *width_out = 64;
        if (signed_out) *signed_out = 1;
        if (is_float_out) *is_float_out = 1;
        return 1;
    default: return 0;
    }
}

int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out) {
    return vir_scalar_info_ex(ty, width_out, signed_out, is_bool_out, NULL);
}


static int vir_is_opaque_struct_depth(const MirModule *mod, const MirType *ty, int depth) {
    if (!mod || !ty || ty->kind != MIR_TY_STRUCT || !ty->name || depth > 32) return 0;
    const MirStruct *st = mir_find_struct(mod, ty->name);
    if (!st || st->is_opaque || (st->inv_expr && st->inv_expr[0])) return 0;
    if (st->field_count == 0) return 1; /* Empty/unit struct (e.g. stateless lambda closure). */
    int saw_opaque = 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        if (vir_is_opaque_local_ty(ft) || vir_is_opaque_struct_depth(mod, ft, depth + 1)) {
            saw_opaque = 1;
        } else if (!vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL)) {
            return 0;
        }
    }
    return saw_opaque;
}

int vir_is_opaque_local_ty_mod(const MirModule *mod, const MirType *ty) {
    return vir_is_opaque_local_ty(ty) || vir_is_opaque_struct_depth(mod, ty, 0);
}

uint32_t vir_struct_leaf_count(const MirModule *mod, const MirStruct *st, int depth) {
    if (!mod || !st || st->is_opaque || st->field_count == 0 || depth > 32) return 0;
    uint32_t total = 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL) ||
            vir_array_info(ft, NULL, NULL, NULL, NULL) ||
            vir_slice_info(ft, NULL, NULL, NULL) ||
            vir_stride_info(ft, NULL, NULL, NULL) ||
            vir_vec_info(ft, NULL, NULL, NULL)) {
            total++;
        } else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
            const MirStruct *sub = mir_find_struct(mod, ft->name);
            uint32_t sc = vir_struct_leaf_count(mod, sub, depth + 1);
            if (sc == 0) return 0;
            total += sc;
        } else {
            return 0;
        }
    }
    return total;
}

static int vir_struct_leaf_type_rec(const MirModule *mod, const MirStruct *st,
                                    uint32_t *rem, const MirType **ty_out, int depth) {
    if (!mod || !st || depth > 32) return 0;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL) ||
            vir_array_info(ft, NULL, NULL, NULL, NULL) ||
            vir_slice_info(ft, NULL, NULL, NULL) ||
            vir_stride_info(ft, NULL, NULL, NULL) ||
            vir_vec_info(ft, NULL, NULL, NULL)) {
            if (*rem == 0) { if (ty_out) *ty_out = ft; return 1; }
            (*rem)--;
        } else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
            const MirStruct *sub = mir_find_struct(mod, ft->name);
            if (vir_struct_leaf_type_rec(mod, sub, rem, ty_out, depth + 1)) return 1;
        } else {
            return 0;
        }
    }
    return 0;
}

int vir_struct_leaf_type(const MirModule *mod, const MirStruct *st, uint32_t leaf_idx,
                         const MirType **ty_out, int depth) {
    uint32_t rem = leaf_idx;
    return vir_struct_leaf_type_rec(mod, st, &rem, ty_out, depth);
}

int vir_struct_proj_leaf_range(const MirModule *mod, const MirStruct *st,
                               const MirProj *projs, uint32_t proj_count,
                               uint32_t *off_out, uint32_t *cnt_out, const MirType **ty_out) {
    if (!mod || !st || !projs || proj_count == 0) return 0;
    uint32_t off = 0;
    const MirStruct *cur = st;
    const MirType *cty = NULL;
    for (uint32_t pi = 0; pi < proj_count; ++pi) {
        if (projs[pi].kind != MIR_PROJ_FIELD || !cur) return 0;
        uint32_t fi = projs[pi].field_index;
        if (fi >= cur->field_count) return 0;
        for (uint32_t k = 0; k < fi; ++k) {
            const MirType *ft = cur->fields[k].type;
            if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL) ||
                vir_array_info(ft, NULL, NULL, NULL, NULL) ||
                vir_slice_info(ft, NULL, NULL, NULL) ||
                vir_stride_info(ft, NULL, NULL, NULL) ||
                vir_vec_info(ft, NULL, NULL, NULL)) off++;
            else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
                uint32_t sc = vir_struct_leaf_count(mod, mir_find_struct(mod, ft->name), 0);
                if (sc == 0) return 0;
                off += sc;
            } else return 0;
        }
        cty = cur->fields[fi].type;
        if (pi + 1 < proj_count) {
            if (!cty || cty->kind != MIR_TY_STRUCT || !cty->name) return 0;
            cur = mir_find_struct(mod, cty->name);
        }
    }
    uint32_t cnt = 0;
    if (vir_scalar_info_ex(cty, NULL, NULL, NULL, NULL) ||
        vir_array_info(cty, NULL, NULL, NULL, NULL) ||
        vir_slice_info(cty, NULL, NULL, NULL) ||
        vir_stride_info(cty, NULL, NULL, NULL) ||
        vir_vec_info(cty, NULL, NULL, NULL)) cnt = 1;
    else if (cty && cty->kind == MIR_TY_STRUCT && cty->name)
        cnt = vir_struct_leaf_count(mod, mir_find_struct(mod, cty->name), 0);
    if (cnt == 0) return 0;
    if (off_out) *off_out = off;
    if (cnt_out) *cnt_out = cnt;
    if (ty_out) *ty_out = cty;
    return 1;
}

/* emit_mode: 0 = assign names only, 1 = assign + declare-const, 2 = init to 0/false */
void vir_struct_init_leaf_syms(Arena *arena, const MirModule *mod, const MirStruct *st,
                               const char *prefix, VirVal *v, uint32_t *leaf_cursor,
                               VirArithMode mode, StrArr *decls, int emit_mode) {
    if (!mod || !st || !v || !leaf_cursor) return;
    v->st_mod = mod;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        const char *fname = st->fields[fi].name ? st->fields[fi].name : "f";
        const char *npfx = (prefix && prefix[0]) ? vir_fmt(arena, "%s__%s", prefix, fname) : fname;
        uint64_t al = 0; uint32_t aw = 0; int asgn = 0, ab = 0;
        if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL)) {
            uint32_t idx = (*leaf_cursor)++;
            uint32_t fw = 0; int fib = 0;
            vir_scalar_info_ex(ft, &fw, NULL, &fib, NULL);
            if (emit_mode == 2) {
                v->elems[idx] = fib ? "false"
                    : (mode == VIR_ARITH_MATH_INT ? "0" : vir_fmt(arena, "(_ bv0 %u)", fw));
            } else {
                v->elems[idx] = arena_strdup(arena, npfx);
                if (emit_mode == 1 && decls)
                    strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                               v->elems[idx], vir_sort_str(arena, mode, fw, fib)));
            }
        } else if (vir_array_info(ft, &al, &aw, &asgn, &ab)) {
            uint32_t idx = (*leaf_cursor)++;
            const char *nm = (npfx && npfx[0])
                ? arena_strdup(arena, npfx) : vir_fmt(arena, "_sarr_%u", idx);
            v->elems[idx] = nm;
            if (emit_mode == 1 && decls)
                strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                           nm, vir_arr_sort_str(arena, aw, ab)));
            else if (emit_mode == 2 && decls) {
                const char *z = ab ? "false" : vir_fmt(arena, "(_ bv0 %u)", aw);
                strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                           nm, vir_arr_sort_str(arena, aw, ab)));
                strarr_push(decls, vir_fmt(arena, "(assert (forall ((_vk (_ BitVec 64))) (=> (bvult _vk (_ bv%llu 64)) (= (select %s _vk) %s))))",
                                           (unsigned long long)al, nm, z));
            }
        } else if (vir_slice_info(ft, &aw, &asgn, &ab) ||
                   vir_stride_info(ft, &aw, &asgn, &ab) ||
                   vir_vec_info(ft, &aw, &asgn, &ab)) {
            uint32_t idx = (*leaf_cursor)++;
            if (emit_mode != 2) {
                int is_v = (ft->kind == MIR_TY_VEC), is_stv = (ft->kind == MIR_TY_STRIDE);
                const char *nm = (npfx && npfx[0]) ? arena_strdup(arena, npfx) : vir_fmt(arena, "_ssl_%u", idx);
                const char *ls = vir_fmt(arena, "%s__len", nm);
                const char *cs = is_v ? vir_fmt(arena, "%s__cap", nm) : NULL;
                const char *sp = is_stv ? vir_fmt(arena, "%s__step", nm) : NULL;
                if (emit_mode == 1 && decls) {
                    strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)", nm, vir_arr_sort_str(arena, aw, ab)));
                    strarr_push(decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", ls));
                    strarr_push(decls, vir_fmt(arena, "(assert (bvsge %s (_ bv0 64)))", ls));
                    if (is_v) {
                        strarr_push(decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", cs));
                        strarr_push(decls, vir_fmt(arena, "(assert (bvuge %s %s))", cs, ls));
                    }
                    if (is_stv) {
                        strarr_push(decls, vir_fmt(arena, "(declare-const %s (_ BitVec 64))", sp));
                        strarr_push(decls, vir_fmt(arena, "(assert (distinct %s (_ bv0 64)))", sp));
                    }
                }
                VirVal slv = { .sym = nm, .width = aw, .is_signed = asgn, .is_bool = ab,
                               .is_slice = 1, .is_stride = is_stv, .is_vec = is_v,
                               .slice_len = ls, .slice_base = "(_ bv0 64)",
                               .stride_step = sp, .vec_cap = cs,
                               .slice_src_local = MIR_NO_LOCAL, .valid = 1 };
                vir_val_set_sub_val(arena, v, idx, &slv);
            }
        } else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
            vir_struct_init_leaf_syms(arena, mod, mir_find_struct(mod, ft->name),
                                      npfx, v, leaf_cursor, mode, decls, emit_mode);
        }
    }
}

void vir_struct_bind_leaves(Arena *arena, const MirModule *mod, const MirStruct *st,
                            const char *prefix, const VirVal *v, uint32_t *leaf_cursor,
                            int force_int, DxSubst *subs, uint32_t *sc) {
    if (!mod || !st || !v || !leaf_cursor) return;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        const char *fname = st->fields[fi].name ? st->fields[fi].name : "f";
        const char *npfx = (prefix && prefix[0]) ? vir_fmt(arena, "%s__%s", prefix, fname) : fname;
        if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL) ||
            vir_array_info(ft, NULL, NULL, NULL, NULL)) {
            uint32_t idx = (*leaf_cursor)++;
            const char *fsym = vir_val_get_elem(v, idx);
            DxSort fs;
            if (!fsym || !dx_sort_from_mir_type(ft, force_int, &fs)) continue;
            DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
            memset(fnd, 0, sizeof(*fnd));
            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = fsym; fnd->sort = fs;
            subs[(*sc)++] = (DxSubst){ .name = arena_strdup(arena, npfx), .expr = fnd };
        } else if (vir_slice_info(ft, NULL, NULL, NULL) ||
                   vir_stride_info(ft, NULL, NULL, NULL) ||
                   vir_vec_info(ft, NULL, NULL, NULL)) {
            uint32_t idx = (*leaf_cursor)++;
            const VirVal *slv = vir_val_get_sub_val(v, idx);
            DxSort fs;
            if (!slv || !dx_sort_from_mir_type(ft, force_int, &fs)) continue;
            DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
            memset(fnd, 0, sizeof(*fnd));
            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = slv->sym; fnd->sort = fs;
            if (slv->is_slice && !slv->is_stride && slv->slice_base &&
                strcmp(slv->slice_base, "(_ bv0 64)") != 0)
                fnd->arr_base_off = slv->slice_base;
            subs[(*sc)++] = (DxSubst){ .name = arena_strdup(arena, npfx), .expr = fnd };
            if (slv->slice_len) {
                DxSort ls = { .kind = DX_SORT_BV, .width = 64, .is_signed = 1 };
                DxNode *lnd = arena_alloc(arena, sizeof(*lnd));
                memset(lnd, 0, sizeof(*lnd));
                lnd->kind = DX_VAR; lnd->is_raw_smt = 1; lnd->name = slv->slice_len; lnd->sort = ls;
                subs[(*sc)++] = (DxSubst){ .name = vir_fmt(arena, "%s__len", npfx), .expr = lnd };
            }
        } else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
            vir_struct_bind_leaves(arena, mod, mir_find_struct(mod, ft->name),
                                   npfx, v, leaf_cursor, force_int, subs, sc);
        }
    }
}

void vir_struct_bind_inv_vars(Arena *arena, const MirModule *mod, const MirStruct *st,
                              const char *prefix, const VirVal *v, uint32_t *leaf_cursor,
                              int force_int, DxVar *vars, uint32_t *vc,
                              DxSubst *subs, uint32_t *sc) {
    if (!mod || !st || !v || !leaf_cursor) return;
    for (uint32_t fi = 0; fi < st->field_count; ++fi) {
        const MirType *ft = st->fields[fi].type;
        const char *fname = st->fields[fi].name ? st->fields[fi].name : "f";
        const char *npfx = (prefix && prefix[0]) ? vir_fmt(arena, "%s__%s", prefix, fname) : fname;
        if (vir_scalar_info_ex(ft, NULL, NULL, NULL, NULL) ||
            vir_array_info(ft, NULL, NULL, NULL, NULL)) {
            uint32_t idx = (*leaf_cursor)++;
            const char *fsym = vir_val_get_elem(v, idx);
            DxSort fs;
            if (!fsym || !dx_sort_from_mir_type(ft, force_int, &fs)) continue;
            vars[(*vc)++] = (DxVar){ .name = arena_strdup(arena, npfx), .sort = fs, .mir_type = ft };
            DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
            memset(fnd, 0, sizeof(*fnd));
            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = fsym; fnd->sort = fs;
            subs[(*sc)++] = (DxSubst){ .name = arena_strdup(arena, npfx), .expr = fnd };
        } else if (vir_slice_info(ft, NULL, NULL, NULL) ||
                   vir_stride_info(ft, NULL, NULL, NULL) ||
                   vir_vec_info(ft, NULL, NULL, NULL)) {
            uint32_t idx = (*leaf_cursor)++;
            const VirVal *slv = vir_val_get_sub_val(v, idx);
            DxSort fs;
            if (!slv || !dx_sort_from_mir_type(ft, force_int, &fs)) continue;
            vars[(*vc)++] = (DxVar){ .name = arena_strdup(arena, npfx), .sort = fs, .mir_type = ft };
            DxNode *fnd = arena_alloc(arena, sizeof(*fnd));
            memset(fnd, 0, sizeof(*fnd));
            fnd->kind = DX_VAR; fnd->is_raw_smt = 1; fnd->name = slv->sym; fnd->sort = fs;
            if (slv->is_slice && !slv->is_stride && slv->slice_base &&
                strcmp(slv->slice_base, "(_ bv0 64)") != 0)
                fnd->arr_base_off = slv->slice_base;
            subs[(*sc)++] = (DxSubst){ .name = arena_strdup(arena, npfx), .expr = fnd };
        } else if (ft && ft->kind == MIR_TY_STRUCT && ft->name) {
            vir_struct_bind_inv_vars(arena, mod, mir_find_struct(mod, ft->name),
                                     npfx, v, leaf_cursor, force_int, vars, vc, subs, sc);
        }
    }
}

int vir_struct_info(const MirModule *mod, const MirType *ty, const MirStruct **st_out) {
    if (!mod || !ty || ty->kind != MIR_TY_STRUCT || !ty->name) return 0;
    const MirStruct *st = mir_find_struct(mod, ty->name);
    if (!vir_struct_leaf_count(mod, st, 0)) return 0;
    if (st_out) *st_out = st;
    return 1;
}

int vir_array_info(const MirType *ty, uint64_t *len_out, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_ARRAY || !ty->inner || ty->array_len == 0) return 0;
    if (!vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out)) return 0;
    if (len_out) *len_out = ty->array_len;
    return 1;
}

int vir_slice_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_VIEW_SLICE || !ty->inner) return 0;
    return vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out);
}

int vir_stride_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_STRIDE || !ty->inner) return 0;
    return vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out);
}

int vir_vec_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out) {
    if (!ty || ty->kind != MIR_TY_VEC || !ty->inner) return 0;
    return vir_scalar_info(ty->inner, ew_out, esgn_out, ebool_out);
}

int vir_opaque_seq_info(const MirType *ty, int *is_vec_out) {
    if (!ty || !ty->inner) return 0;
    if (ty->kind != MIR_TY_VIEW_SLICE && ty->kind != MIR_TY_VEC) return 0;
    if (vir_scalar_info(ty->inner, NULL, NULL, NULL)) return 0;
    if (is_vec_out) *is_vec_out = (ty->kind == MIR_TY_VEC);
    return 1;
}

int vir_elem_dtor_not_total(const MirModule *mod, const MirType *ty) {
    if (!mod || !ty) return 0;
    if (ty->kind == MIR_TY_STRUCT && ty->name) {
        const MirStruct *s = mir_find_struct(mod, ty->name);
        if (s && s->destructor && !s->destructor->assurance.is_total) return 1;
        if (s) {
            for (uint32_t fi = 0; fi < s->field_count; ++fi)
                if (vir_elem_dtor_not_total(mod, s->fields[fi].type)) return 1;
        }
    } else if (ty->inner && (ty->kind == MIR_TY_ARRAY || ty->kind == MIR_TY_VEC ||
                             ty->kind == MIR_TY_OWNER || ty->kind == MIR_TY_HEAP)) {
        return vir_elem_dtor_not_total(mod, ty->inner);
    }
    return 0;
}

static int vir_enum_info_depth(const MirModule *mod, const MirType *ty, const MirEnum **en_out, int depth) {
    if (!mod || !ty || ty->kind != MIR_TY_ENUM || !ty->name || depth > 32) return 0;
    const MirEnum *en = mir_find_enum(mod, ty->name);
    if (!en || en->variant_count == 0) return 0;
    for (uint32_t vi = 0; vi < en->variant_count; ++vi) {
        for (uint32_t pi = 0; pi < en->variants[vi].payload_count; ++pi) {
            const MirType *pt = en->variants[vi].payload_types[pi];
            uint32_t w = 0; int s = 0, b = 0, isf = 0;
            if (vir_scalar_info_ex(pt, &w, &s, &b, &isf) && !isf) continue;
            if (vir_enum_info_depth(mod, pt, NULL, depth + 1)) continue;
            return 0;
        }
    }
    if (en_out) *en_out = en;
    return 1;
}

int vir_enum_info(const MirModule *mod, const MirType *ty, const MirEnum **en_out) {
    return vir_enum_info_depth(mod, ty, en_out, 0);
}

void vir_val_alloc_elems(Arena *arena, VirVal *v, uint32_t count) {
    if (!v) return;
    if (count == 0) { v->elems = NULL; v->elem_count = 0; return; }
    const char **arr = arena_alloc(arena, sizeof(const char *) * count);
    memset(arr, 0, sizeof(const char *) * count);
    v->elems = arr;
    v->elem_count = count;
}

void vir_val_set_elem(Arena *arena, VirVal *v, uint32_t idx, const char *sym) {
    if (!v) return;
    uint32_t need = (idx + 1u > v->elem_count) ? (idx + 1u) : v->elem_count;
    const char **arr = arena_alloc(arena, sizeof(const char *) * need);
    memset(arr, 0, sizeof(const char *) * need);
    if (v->elems && v->elem_count)
        memcpy(arr, v->elems, sizeof(const char *) * v->elem_count);
    arr[idx] = sym;
    v->elems = arr;
    v->elem_count = need;
}

const char *vir_val_get_elem(const VirVal *v, uint32_t idx) {
    if (!v || !v->elems || idx >= v->elem_count) return NULL;
    return v->elems[idx];
}

void vir_val_set_sub_val(Arena *arena, VirVal *v, uint32_t idx, const VirVal *sub) {
    if (!v || !sub) return;
    uint32_t need = (idx + 1u > v->elem_count) ? (idx + 1u) : v->elem_count;
    if (need > v->elem_count || !v->elems) {
        const char **arr = arena_alloc(arena, sizeof(const char *) * need);
        memset(arr, 0, sizeof(const char *) * need);
        if (v->elems && v->elem_count)
            memcpy(arr, v->elems, sizeof(const char *) * v->elem_count);
        v->elems = arr;
    }
    if (need > v->elem_count || !v->elem_vals) {
        VirVal *varr = arena_alloc(arena, sizeof(VirVal) * need);
        memset(varr, 0, sizeof(VirVal) * need);
        if (v->elem_vals && v->elem_count)
            memcpy(varr, v->elem_vals, sizeof(VirVal) * v->elem_count);
        v->elem_vals = varr;
    }
    v->elem_count = need;
    v->elems[idx] = sub->sym;
    v->elem_vals[idx] = *sub;
}

const VirVal *vir_val_get_sub_val(const VirVal *v, uint32_t idx) {
    if (!v || !v->elem_vals || idx >= v->elem_count || !v->elem_vals[idx].valid) return NULL;
    return &v->elem_vals[idx];
}

VirVal vir_val_clone_elems_copy(Arena *arena, const VirVal *v) {
    VirVal cp = *v;
    if (v->elems && v->elem_count) {
        const char **arr = arena_alloc(arena, sizeof(const char *) * v->elem_count);
        memcpy(arr, v->elems, sizeof(const char *) * v->elem_count);
        cp.elems = arr;
    }
    if (v->elem_vals && v->elem_count) {
        VirVal *varr = arena_alloc(arena, sizeof(VirVal) * v->elem_count);
        memcpy(varr, v->elem_vals, sizeof(VirVal) * v->elem_count);
        cp.elem_vals = varr;
    }
    return cp;
}

const char *vir_utf8_boundary_pred(Arena *arena, const char *bytes, const char *index, const char *length) {
    const char *interior = bytes
        ? vir_fmt(arena, "(not (= (bvand (select %s %s) (_ bv192 8)) (_ bv128 8)))", bytes, index)
        : "false";
    return vir_fmt(arena, "(or (= %s (_ bv0 64)) (= %s %s) %s)", index, index, length, interior);
}

int vir_split_top_level_commas(Arena *arena, const char *expr, const char ***parts_out, uint32_t *count_out) {
    *parts_out = NULL;
    *count_out = 0;
    if (!expr || !expr[0]) return 0;
    uint32_t cap = 4u, cnt = 0;
    const char **parts = arena_alloc(arena, sizeof(*parts) * cap);
    const char *start = expr;
    int pdepth = 0, bdepth = 0, in_str = 0;
    for (const char *p = expr; ; ++p) {
        char c = *p;
        if (in_str) {
            if (c == '\\' && p[1]) { p++; continue; }
            if (c == '"') in_str = 0;
            if (c != '\0') continue;
        } else if (c == '"') {
            in_str = 1; continue;
        } else if (c == '(') {
            pdepth++; continue;
        } else if (c == ')' && pdepth > 0) {
            pdepth--; continue;
        } else if (c == '[') {
            bdepth++; continue;
        } else if (c == ']' && bdepth > 0) {
            bdepth--; continue;
        }
        if ((c == ',' && pdepth == 0 && bdepth == 0) || c == '\0') {
            const char *s = start, *e = p;
            while (s < e && (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r')) s++;
            while (e > s && (e[-1] == ' ' || e[-1] == '\t' || e[-1] == '\n' || e[-1] == '\r')) e--;
            if (s == e) return 0;
            if (cnt == cap) {
                cap *= 2u;
                const char **np = arena_alloc(arena, sizeof(*np) * cap);
                memcpy(np, parts, sizeof(*np) * cnt);
                parts = np;
            }
            size_t len = (size_t)(e - s);
            char *item = arena_alloc(arena, len + 1);
            memcpy(item, s, len);
            item[len] = '\0';
            parts[cnt++] = item;
            if (c == '\0') break;
            start = p + 1;
        }
    }
    *parts_out = parts;
    *count_out = cnt;
    return cnt > 0;
}

const char *vir_lex_term_pred_w(Arena *arena, VirArithMode mode, uint32_t mw,
                                const char *const *cur_m, const char *const *next_m, uint32_t cnt) {
    const char *z = (mode == VIR_ARITH_MATH_INT) ? "0" : vir_fmt(arena, "(_ bv0 %u)", mw);
    const char *ge = (mode == VIR_ARITH_MATH_INT) ? ">=" : "bvsge";
    const char *lt = (mode == VIR_ARITH_MATH_INT) ? "<" : "bvslt";
    if (cnt == 0) return "false";
    if (cnt == 1) {
        return vir_fmt(arena, "(and (%s %s %s) (and (%s %s %s) (%s %s %s)))",
                       ge, cur_m[0], z, ge, next_m[0], z, lt, next_m[0], cur_m[0]);
    }
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return "false";
    fputs("(and (and", f);
    for (uint32_t i = 0; i < cnt; ++i)
        fprintf(f, " (%s %s %s) (%s %s %s)", ge, cur_m[i], z, ge, next_m[i], z);
    fputs(") (or", f);
    for (uint32_t i = 0; i < cnt; ++i) {
        if (i == 0) {
            fprintf(f, " (%s %s %s)", lt, next_m[0], cur_m[0]);
        } else {
            fputs(" (and", f);
            for (uint32_t j = 0; j < i; ++j)
                fprintf(f, " (= %s %s)", next_m[j], cur_m[j]);
            fprintf(f, " (%s %s %s))", lt, next_m[i], cur_m[i]);
        }
    }
    fputs("))", f);
    fclose(f);
    const char *res = arena_strdup(arena, buf);
    free(buf);
    return res;
}

const char *vir_lex_term_pred(Arena *arena, VirArithMode mode,
                              const char *const *cur_m, const char *const *next_m, uint32_t cnt) {
    return vir_lex_term_pred_w(arena, mode, 66u, cur_m, next_m, cnt);
}

int vir_res_payload_ok(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    uint32_t w = 0; int s = 0, b = 0, isf = 0; uint64_t al = 0;
    const MirStruct *st = NULL;
    if (!ty) return 0;
    if (vir_scalar_info_ex(ty, &w, &s, &b, &isf) && !isf) return 1;
    if (mode == VIR_ARITH_MATH_INT) return 0;
    if (vir_struct_info(mod, ty, &st)) return 1;
    if (vir_enum_info(mod, ty, NULL)) return 1;
    if (vir_array_info(ty, &al, &w, &s, &b)) return 1;
    if (vir_slice_info(ty, &w, &s, &b) || vir_stride_info(ty, &w, &s, &b) || vir_vec_info(ty, &w, &s, &b)) return 1;
    return 0;
}

int vir_res_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    return ty && ty->kind == MIR_TY_RESULT &&
           vir_res_payload_ok(mod, ty->inner, mode) &&
           vir_res_payload_ok(mod, ty->error, mode);
}

int vir_opt_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode) {
    return ty && ty->kind == MIR_TY_OPTION &&
           vir_res_payload_ok(mod, ty->inner, mode);
}

int vir_is_opaque_local_ty(const MirType *ty) {
    return ty && (ty->kind == MIR_TY_VIEW_REF || ty->kind == MIR_TY_OWNER ||
                  ty->kind == MIR_TY_HEAP || ty->kind == MIR_TY_SHARED ||
                  ty->kind == MIR_TY_ATOMIC_SHARED || ty->kind == MIR_TY_ATOMIC ||
                  ty->kind == MIR_TY_SIMD || ty->kind == MIR_TY_SIMD_MASK ||
                  ty->kind == MIR_TY_FAULT || ty->kind == MIR_TY_RAW_PTR ||
                  ty->kind == MIR_TY_CALLBACK || ty->kind == MIR_TY_BOX_LAMBDA ||
                  ty->kind == MIR_TY_VOID);
}

int vir_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 unsigned long long *max_out) {
    for (uint32_t i = 0; i < depth; ++i)
        if (stack[i] == fn) return 0;
    stack[depth] = fn;
    unsigned long long cur = 1;
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        for (uint32_t ii = 0; ii < fn->blocks[bi].inst_count; ++ii) {
            const MirInst *in = &fn->blocks[bi].insts[ii];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            unsigned long long sub = 0;
            if (!vir_static_call_depth(mod, c, stack, depth + 1, &sub)) return 0;
            if (sub + 1 > cur) cur = sub + 1;
        }
    }
    *max_out = cur;
    return 1;
}

void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi) {
    if (w == 8)       { *lo = INT8_MIN;  *hi = INT8_MAX;  }
    else if (w == 16) { *lo = INT16_MIN; *hi = INT16_MAX; }
    else if (w == 32) { *lo = INT32_MIN; *hi = INT32_MAX; }
    else              { *lo = INT64_MIN; *hi = INT64_MAX; }
}

uint64_t int_max_unsigned(uint32_t w) {
    if (w == 8)  return UINT8_MAX;
    if (w == 16) return UINT16_MAX;
    if (w == 32) return UINT32_MAX;
    return UINT64_MAX;
}

const char *smt_int_lit(Arena *arena, int64_t v) {
    if (v >= 0) return vir_fmt(arena, "%lld", (long long)v);
    if (v == INT64_MIN) return arena_strdup(arena, "(- 9223372036854775808)");
    return vir_fmt(arena, "(- %lld)", (long long)(-v));
}

const char *smt_uint_lit(Arena *arena, uint64_t v) {
    return vir_fmt(arena, "%llu", (unsigned long long)v);
}

const char *vir_smt_signed_min(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(- 170141183460469231731687303715884105728)");
    int64_t lo = 0, hi = 0;
    int_bounds_signed(w, &lo, &hi);
    return smt_int_lit(arena, lo);
}

const char *vir_smt_signed_max(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "170141183460469231731687303715884105727");
    int64_t lo = 0, hi = 0;
    int_bounds_signed(w, &lo, &hi);
    return smt_int_lit(arena, hi);
}

const char *vir_smt_unsigned_max(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "340282366920938463463374607431768211455");
    return smt_uint_lit(arena, int_max_unsigned(w));
}

const char *vir_bv_min_signed_str(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv170141183460469231731687303715884105728 128)");
    uint64_t sbit = (w == 64u) ? (1ULL << 63) : (1ULL << (w - 1u));
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)sbit, w);
}

const char *vir_bv_all_ones_str(Arena *arena, uint32_t w) {
    if (w == 128u) return arena_strdup(arena, "(_ bv340282366920938463463374607431768211455 128)");
    uint64_t none = (w == 64u) ? UINT64_MAX : ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)none, w);
}

void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]) {
    char *mir_txt = mir_print_func(arena, fn);
    char *sig_txt = mir_print_func_sig(arena, fn);
    size_t sl = strlen(sig_txt), ml = strlen(mir_txt);
    char *buf = malloc(sl + ml + 32);
    if (!buf) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    int hdr = snprintf(buf, sl + ml + 32, "wky_vir_mir v%u\n", WKY_MIR_CHECKER_VERSION);
    memcpy(buf + hdr, sig_txt, sl);
    memcpy(buf + hdr + sl, mir_txt, ml);
    still_sha256_hex((const unsigned char *)buf, (size_t)hdr + sl + ml, out_hex);
    free(buf);
}


const char *vir_arr_sort_str(Arena *arena, uint32_t ew, int ebool) {
    return vir_fmt(arena, "(Array (_ BitVec 64) %s)",
                   ebool ? "Bool" : vir_fmt(arena, "(_ BitVec %u)", ew));
}

int vir_proj_idx64(Arena *arena, const MirSymExpr *ix, uint32_t lc,
                          const VirVal *vals, const char **out_idx64) {
    if (!ix) return 0;
    if (ix->kind == MIR_SYM_CONST && ix->value >= 0) {
        *out_idx64 = vir_fmt(arena, "(_ bv%llu 64)", (unsigned long long)ix->value);
        return 1;
    }
    if (ix->kind == MIR_SYM_LOCAL && ix->local_id < lc &&
        vals[ix->local_id].valid && !vals[ix->local_id].is_array && !vals[ix->local_id].is_bool) {
        uint32_t w = vals[ix->local_id].width;
        if (w == 64) *out_idx64 = vals[ix->local_id].sym;
        else if (w < 64) *out_idx64 = vir_fmt(arena, "((_ zero_extend %u) %s)", 64u - w, vals[ix->local_id].sym);
        else return 0;
        return 1;
    }
    return 0;
}



void virobvec_push(VirObVec *v, VirObligation ob) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 16;
        VirObligation *ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = ob;
}


void strarr_push(StrArr *v, const char *s) {
    if (v->count == v->cap) {
        uint32_t nc = v->cap ? v->cap * 2 : 32;
        const char **ni = realloc(v->items, sizeof(*ni) * nc);
        if (!ni) abort();
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->count++] = s;
}

void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
                                 char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) { memset(out_hex, '0', 64); out_hex[64] = '\0'; return; }
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "e%u:%d:%u:%d:%d:%s|", i, entry_vals[i].valid, entry_vals[i].width,
                entry_vals[i].is_signed, entry_vals[i].is_bool,
                entry_vals[i].valid ? entry_vals[i].sym : "-");
    }
    fputc('\n', f);
    for (uint32_t i = 0; i < lc; ++i) {
        fprintf(f, "c%u:%d:%u:%d:%d:%s|", i, cur_vals[i].valid, cur_vals[i].width,
                cur_vals[i].is_signed, cur_vals[i].is_bool,
                cur_vals[i].valid ? cur_vals[i].sym : "-");
    }
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}


int vir_struct_has_inv(const MirStruct *st) {
    return st && st->inv_expr && st->inv_expr[0];
}

int vir_build_ref_pred(Arena *arena, const MirModule *mod, const char *ref_name,
                              const VirVal *v, VirArithMode mode,
                              const char **pred_out, char *err_buf, size_t err_cap) {
    const MirRefinement *rf = mir_find_refinement(mod, ref_name);
    if (!rf || !rf->pred_expr || !rf->base_type) {
        snprintf(err_buf, err_cap, "vir: unknown refinement type '%s' (fail-closed)", ref_name ? ref_name : "?");
        return 0;
    }
    if (!v || !v->valid || v->is_float || v->is_array || v->is_struct) {
        snprintf(err_buf, err_cap, "vir: cannot check refinement '%s' on unmodeled/non-scalar value", ref_name);
        return 0;
    }
    DxSort bs;
    if (!dx_sort_from_mir_type(rf->base_type, mode == VIR_ARITH_MATH_INT, &bs)) {
        snprintf(err_buf, err_cap, "vir: unsupported refinement base type for '%s'", ref_name);
        return 0;
    }
    DxVar dv = { .name = "it", .sort = bs, .mir_type = rf->base_type };
    DxNode *pn = NULL; int esc = 0;
    if (!dx_parse_and_check(arena, mod, rf->pred_expr, &dv, 1, mode == VIR_ARITH_MATH_INT, 0, 1,
                            &pn, NULL, &esc, err_buf, err_cap))
        return 0;
    DxNode nd = { .kind = DX_VAR, .name = v->sym, .is_raw_smt = 1, .sort = bs };
    DxSubst sub = { .name = "it", .expr = &nd };
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return 0;
    dx_emit_smt(f, pn, "v_", &sub, 1);
    fclose(f);
    *pred_out = arena_strdup(arena, buf);
    free(buf);
    return 1;
}

int vir_build_struct_inv_pred(Arena *arena, const MirModule *mod, const MirStruct *st,
                                     const VirVal *v, VirArithMode mode,
                                     const char **pred_out, char *err_buf, size_t err_cap) {
    if (!vir_struct_has_inv(st)) { *pred_out = NULL; return 1; }
    if (!v || !v->valid || !v->is_struct || !v->st) {
        snprintf(err_buf, err_cap, "vir: cannot check struct @inv on unmodeled '%s'", st->name ? st->name : "?");
        return 0;
    }
    uint32_t lc_st = vir_struct_leaf_count(mod, st, 0);
    if (!lc_st) {
        snprintf(err_buf, err_cap, "vir: cannot check struct @inv on non-scalar-leaf '%s'", st->name ? st->name : "?");
        return 0;
    }
    for (uint32_t li = 0; li < lc_st; ++li) {
        if (!vir_val_get_elem(v, li)) {
            snprintf(err_buf, err_cap, "vir: uninitialized leaf field %u checking @inv on '%s'",
                     li, st->name ? st->name : "?");
            return 0;
        }
    }
    DxVar *vars = arena_alloc(arena, sizeof(*vars) * lc_st);
    DxSubst *subs = arena_alloc(arena, sizeof(*subs) * lc_st);
    uint32_t vc = 0, sc = 0, cur = 0;
    vir_struct_bind_inv_vars(arena, mod, st, "", v, &cur, mode == VIR_ARITH_MATH_INT, vars, &vc, subs, &sc);
    DxNode *in_ = NULL; int esc = 0;
    if (!dx_parse_and_check(arena, mod, st->inv_expr, vars, vc, mode == VIR_ARITH_MATH_INT, 0, 1,
                            &in_, NULL, &esc, err_buf, err_cap))
        return 0;
    char *buf = NULL; size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return 0;
    dx_emit_smt(f, in_, "v_", subs, sc);
    fclose(f);
    *pred_out = arena_strdup(arena, buf);
    free(buf);
    return 1;
}

int vir_struct_all_fields_valid(const VirVal *v) {
    if (!v || !v->is_struct || !v->st || v->elem_count == 0) return 0;
    for (uint32_t fi = 0; fi < v->elem_count; ++fi)
        if (!vir_val_get_elem(v, fi)) return 0;
    return 1;
}

static void vir_try_synth_canon_for(Arena *arena, const MirFunc *fn, VirLoop *lp) {
    if (!fn || !lp || (lp->inv_expr && lp->inv_expr[0])) return;
    uint32_t lc = fn->local_count, nb = fn->block_count;
    const MirBlock *hb = &fn->blocks[lp->header_bb];
    if (hb->term.kind != MIR_TERM_COND_BR) return;
    uint32_t body_bb = hb->term.target;
    if (body_bb >= nb || !lp->in_loop[body_bb] || body_bb == lp->header_bb) return;
    if (hb->term.else_target < nb && lp->in_loop[hb->term.else_target]) return;
    /* Follow linear body chain (supports arbitrary loop block & accumulator counts). */
    uint32_t chain_cap = nb ? nb : 1u, chain_cnt = 0;
    uint32_t *chain = arena_alloc(arena, sizeof(uint32_t) * chain_cap);
    uint32_t cur_b = body_bb;
    while (cur_b != lp->header_bb) {
        if (cur_b >= nb || !lp->in_loop[cur_b] || chain_cnt >= chain_cap) return;
        for (uint32_t k = 0; k < chain_cnt; ++k) if (chain[k] == cur_b) return;
        chain[chain_cnt++] = cur_b;
        const MirTerm *bt = &fn->blocks[cur_b].term;
        if (bt->kind != MIR_TERM_BR) return;
        cur_b = bt->target;
    }
    if (chain_cnt == 0) return;
    uint32_t in_cnt_tot = 1u + chain_cnt;
    uint32_t loop_tot = 0;
    for (uint32_t b = 0; b < nb; ++b) if (lp->in_loop[b]) loop_tot++;
    if (loop_tot != in_cnt_tot) return;
    const MirInst *cmp_in = NULL;
    uint32_t hi_slice_lid = MIR_NO_LOCAL;
    int64_t hi_const_val = 0;
    int hi_is_const = 0;
    uint32_t cond_l = hb->term.cond_local;
    for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
        const MirInst *in = &hb->insts[ii];
        if (in->op == MIR_OP_WRAP_BINOP && in->sub_op == MIR_BIN_AND &&
            in->dst_local == hb->term.cond_local &&
            in->has_src_path && in->has_src2_path &&
            in->src_path.proj_count == 0 && in->src2_path.proj_count == 0) {
            /* Mixed-sign header pattern: (gray.len >= 0) && (i < (u64)gray.len). */
            uint32_t c1 = in->src_path.root_local, c2 = in->src2_path.root_local;
            for (uint32_t jj = 0; jj < hb->inst_count; ++jj) {
                const MirInst *cj = &hb->insts[jj];
                if (cj->op == MIR_OP_CMP && (cj->dst_local == c1 || cj->dst_local == c2) &&
                    (cj->sub_op == MIR_CMP_LT || cj->sub_op == MIR_CMP_LE)) {
                    cond_l = cj->dst_local;
                    break;
                }
            }
            break;
        }
    }
    for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
        const MirInst *in = &hb->insts[ii];
        if (in->op == MIR_OP_CMP && in->dst_local == cond_l &&
            in->has_src_path && in->has_src2_path &&
            in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
            (in->sub_op == MIR_CMP_LT || in->sub_op == MIR_CMP_LE ||
             in->sub_op == MIR_CMP_GT || in->sub_op == MIR_CMP_GE))
            cmp_in = in;
    }
    if (!cmp_in) return;
    uint32_t iv = cmp_in->src_path.root_local, hi = cmp_in->src2_path.root_local;
    if (iv >= lc || hi >= lc || !lp->mod_locals[iv]) return;
    if (!fn->locals[iv].name || !fn->locals[hi].name) return;
    int iv_is_seq_temp = 0;
    if (fn->locals[iv].is_temp) {
        /* Allow sequence_header synthetic temp loop index if marked loop_index. */
        iv_is_seq_temp = 1;
    }
    uint32_t eff_hi = hi;
    for (int hop = 0; hop < 4; ++hop) {
        int stepped = 0;
        for (uint32_t ii = 0; ii < hb->inst_count; ++ii) {
            const MirInst *in = &hb->insts[ii];
            if (in->dst_local != eff_hi) continue;
            if ((in->op == MIR_OP_CAST || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
                eff_hi = in->src_path.root_local;
                stepped = 1;
                break;
            }
            if (in->op == MIR_OP_SLICE_LEN && in->has_src_path && in->src_path.proj_count == 0 &&
                in->src_path.root_local < lc && fn->locals[in->src_path.root_local].name &&
                !fn->locals[in->src_path.root_local].is_temp &&
                !(lp->mod_meta_locals && lp->mod_meta_locals[in->src_path.root_local])) {
                hi_slice_lid = in->src_path.root_local;
                hi_is_const = 0;
            } else if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi) {
                hi_is_const = 1;
                hi_const_val = in->int_imm;
                hi_slice_lid = MIR_NO_LOCAL;
            }
        }
        if (!stepped) break;
    }
    if (hi_slice_lid == MIR_NO_LOCAL && !hi_is_const && lp->mod_locals[hi]) return;
    const char *hin = NULL;
    int iv_is_u = 0;
    {
        uint32_t iw = 0; int isgn = 0, iib = 0;
        if (vir_scalar_info_ex(fn->locals[iv].type, &iw, &isgn, &iib, NULL) && !iib && !isgn && iw == 64)
            iv_is_u = 1;
    }
    if (hi_slice_lid != MIR_NO_LOCAL)
        hin = iv_is_u ? vir_fmt(arena, "(u64)%s.len", fn->locals[hi_slice_lid].name)
                      : vir_fmt(arena, "%s.len", fn->locals[hi_slice_lid].name);
    else if (hi_is_const) hin = vir_fmt(arena, "%lld", (long long)hi_const_val);
    else if (!fn->locals[hi].is_temp) hin = fn->locals[hi].name;
    int asc = (cmp_in->sub_op == MIR_CMP_LT || cmp_in->sub_op == MIR_CMP_LE);
    int64_t step = 0;
    uint32_t acc_cap = lc ? lc : 1u, acc_cnt = 0;
    uint32_t *acc_lids = arena_alloc(arena, sizeof(uint32_t) * acc_cap);
    int64_t *acc_deltas = arena_alloc(arena, sizeof(int64_t) * acc_cap);
    int64_t *tmp_const = lc ? arena_alloc(arena, sizeof(int64_t) * lc) : NULL;
    unsigned char *tmp_is_c = lc ? arena_alloc(arena, lc) : NULL;
    unsigned char *tmp_is_iv = lc ? arena_alloc(arena, lc) : NULL;
    if (lc) { memset(tmp_is_c, 0, lc); memset(tmp_is_iv, 0, lc); }
    /* Track prefix writes: buf[iv] = const, buf[iv] = param, or dst[iv] = src[iv]. */
    typedef struct { uint32_t buf_lid; int kind; int64_t cval; uint32_t src_lid; } PfxWr;
    uint32_t *tmp_elem_src = lc ? arena_alloc(arena, sizeof(uint32_t) * lc) : NULL;
    if (lc) for (uint32_t k = 0; k < lc; ++k) tmp_elem_src[k] = MIR_NO_LOCAL;
    PfxWr *pfx_wrs = NULL; uint32_t pfx_cnt = 0, pfx_cap = 0;
    for (uint32_t ci = 0; ci < chain_cnt; ++ci) {
        const MirBlock *bb = &fn->blocks[chain[ci]];
        for (uint32_t ii = 0; ii < bb->inst_count; ++ii) {
            const MirInst *in = &bb->insts[ii];
            if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi && in->dst_local < lc) {
                tmp_const[in->dst_local] = in->int_imm; tmp_is_c[in->dst_local] = 1;
                tmp_is_iv[in->dst_local] = 0; tmp_elem_src[in->dst_local] = MIR_NO_LOCAL;
            } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE || in->op == MIR_OP_LOAD) &&
                       in->has_src_path && in->src_path.proj_count == 1 &&
                       in->src_path.projs[0].kind == MIR_PROJ_INDEX &&
                       in->src_path.root_local < lc && in->dst_local < lc) {
                uint32_t sl = in->src_path.root_local;
                const MirSymExpr *sx = &in->src_path.projs[0].index_expr;
                int sx_is_iv = (sx->kind == MIR_SYM_LOCAL &&
                                (sx->local_id == iv || (sx->local_id < lc && tmp_is_iv[sx->local_id])));
                const MirType *st_ = fn->locals[sl].type;
                if (sx_is_iv && !lp->mod_locals[sl] && fn->locals[sl].name && !fn->locals[sl].is_temp &&
                    st_ && (st_->kind == MIR_TY_ARRAY || st_->kind == MIR_TY_VIEW_SLICE))
                    tmp_elem_src[in->dst_local] = sl;
                else
                    tmp_elem_src[in->dst_local] = MIR_NO_LOCAL;
                tmp_is_c[in->dst_local] = 0; tmp_is_iv[in->dst_local] = 0;
            } else if ((in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                       in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc &&
                       in->dst_local < lc) {
                tmp_is_c[in->dst_local] = tmp_is_c[in->src_path.root_local];
                tmp_const[in->dst_local] = tmp_const[in->src_path.root_local];
                tmp_is_iv[in->dst_local] = (in->src_path.root_local == iv) || tmp_is_iv[in->src_path.root_local];
                tmp_elem_src[in->dst_local] = tmp_elem_src[in->src_path.root_local];
            } else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                       in->has_dst_path && in->dst_path.proj_count == 1 &&
                       in->dst_path.projs[0].kind == MIR_PROJ_INDEX &&
                       in->dst_path.root_local < lc &&
                       in->has_src_path && in->src_path.proj_count == 0 &&
                       in->src_path.root_local < lc) {
                uint32_t bl = in->dst_path.root_local, sl = in->src_path.root_local;
                const MirType *bt = fn->locals[bl].type;
                const MirSymExpr *ix = &in->dst_path.projs[0].index_expr;
                int ix_is_iv = (ix->kind == MIR_SYM_LOCAL &&
                                (ix->local_id == iv || (ix->local_id < lc && tmp_is_iv[ix->local_id])));
                if (ix_is_iv && bt && (bt->kind == MIR_TY_ARRAY || bt->kind == MIR_TY_VIEW_SLICE) &&
                    bt->inner && vir_scalar_info_ex(bt->inner, NULL, NULL, NULL, NULL) &&
                    fn->locals[bl].name && !fn->locals[bl].is_temp) {
                    int pkind = -1; int64_t cv = 0; uint32_t es = MIR_NO_LOCAL;
                    if (tmp_is_c[sl]) { pkind = 0; cv = tmp_const[sl]; }
                    else if (tmp_elem_src[sl] != MIR_NO_LOCAL && tmp_elem_src[sl] != bl) { pkind = 2; es = tmp_elem_src[sl]; }
                    else if (!lp->mod_locals[sl] && fn->locals[sl].name && !fn->locals[sl].is_temp &&
                             vir_scalar_info_ex(fn->locals[sl].type, NULL, NULL, NULL, NULL)) { pkind = 1; es = sl; }
                    if (pkind >= 0) {
                        if (pfx_cnt == pfx_cap) {
                            pfx_cap = pfx_cap ? pfx_cap * 2u : 4u;
                            PfxWr *nw = arena_alloc(arena, sizeof(*nw) * pfx_cap);
                            if (pfx_cnt) memcpy(nw, pfx_wrs, sizeof(*nw) * pfx_cnt);
                            pfx_wrs = nw;
                        }
                        pfx_wrs[pfx_cnt++] = (PfxWr){ .buf_lid = bl, .kind = pkind, .cval = cv, .src_lid = es };
                    }
                }
            } else if ((in->op == MIR_OP_CHECKED_BINOP || in->op == MIR_OP_WRAP_BINOP) &&
                       (in->sub_op == MIR_BIN_ADD || in->sub_op == MIR_BIN_SUB) &&
                       in->has_src_path && in->has_src2_path &&
                       in->src_path.proj_count == 0 && in->src2_path.proj_count == 0 &&
                       in->src2_path.root_local < lc && tmp_is_c[in->src2_path.root_local]) {
                uint32_t base = in->src_path.root_local;
                int64_t d = (in->sub_op == MIR_BIN_ADD) ? tmp_const[in->src2_path.root_local]
                                                        : -tmp_const[in->src2_path.root_local];
                uint32_t dst = in->dst_local;
                if (ii + 1 < bb->inst_count && bb->insts[ii + 1].op == MIR_OP_STORE &&
                    bb->insts[ii + 1].has_dst_path && bb->insts[ii + 1].dst_path.proj_count == 0 &&
                    bb->insts[ii + 1].has_src_path && bb->insts[ii + 1].src_path.proj_count == 0 &&
                    bb->insts[ii + 1].src_path.root_local == dst) {
                    dst = bb->insts[ii + 1].dst_path.root_local;
                }
                if (dst == iv && base == iv) {
                    if (step != 0) return;
                    step = d;
                } else if (dst == base && dst < lc && fn->locals[dst].name && !fn->locals[dst].is_temp &&
                           dst != iv && acc_cnt < acc_cap && d != 0) {
                    acc_lids[acc_cnt] = dst; acc_deltas[acc_cnt] = d; acc_cnt++;
                }
            }
        }
    }
    if ((asc && step <= 0) || (!asc && step >= 0)) return;
    uint32_t pre_bb = UINT32_MAX;
    for (uint32_t p = 0; p < nb; ++p) {
        if (lp->in_loop[p]) continue;
        const MirTerm *pt = &fn->blocks[p].term;
        if ((pt->kind == MIR_TERM_BR && pt->target == lp->header_bb) ||
            (pt->kind == MIR_TERM_COND_BR && (pt->target == lp->header_bb || pt->else_target == lp->header_bb))) {
            if (pre_bb != UINT32_MAX) return;
            pre_bb = p;
        }
    }
    if (pre_bb == UINT32_MAX) return;
    int64_t *pre_c = lc ? arena_alloc(arena, sizeof(int64_t) * lc) : NULL;
    unsigned char *pre_is_c = lc ? arena_alloc(arena, lc) : NULL;
    if (lc) memset(pre_is_c, 0, lc);
    const MirBlock *pb = &fn->blocks[pre_bb];
    int has_loop_index_marker = 0;
    for (uint32_t ii = 0; ii < pb->inst_count; ++ii) {
        const MirInst *in = &pb->insts[ii];
        if (in->op == MIR_OP_LOOP_INDEX && in->dst_local == iv) {
            has_loop_index_marker = 1;
        } else if (in->op == MIR_OP_CONST_INT && !in->has_int_imm_hi && in->dst_local < lc) {
            pre_c[in->dst_local] = in->int_imm; pre_is_c[in->dst_local] = 1;
        } else if ((in->op == MIR_OP_STORE || in->op == MIR_OP_COPY || in->op == MIR_OP_MOVE) &&
                   in->has_src_path && in->src_path.proj_count == 0 && in->src_path.root_local < lc) {
            uint32_t dl = (in->op == MIR_OP_STORE && in->has_dst_path && in->dst_path.proj_count == 0)
                              ? in->dst_path.root_local : in->dst_local;
            if (dl < lc) { pre_is_c[dl] = pre_is_c[in->src_path.root_local]; pre_c[dl] = pre_c[in->src_path.root_local]; }
        }
    }
    if (!has_loop_index_marker || iv >= lc || !pre_is_c[iv]) return;
    int64_t lo = pre_c[iv];
    if (!hin && iv_is_seq_temp) {
        /* For sequence_header loops (e.g. `for (i in 0..buf.len step 1)`), keep bound as temp local! */
        if (fn->locals[hi].name && !lp->mod_locals[hi]) hin = fn->locals[hi].name;
    }
    if (!hin) return;
    if (iv_is_seq_temp) {
        if (lp->synth_var_count < 2) lp->synth_var_lids[lp->synth_var_count++] = iv;
        if (fn->locals[hi].is_temp && lp->synth_var_count < 2)
            lp->synth_var_lids[lp->synth_var_count++] = hi;
    }
    char *inv_buf = NULL;
    size_t inv_sz = 0;
    FILE *inv_f = open_memstream(&inv_buf, &inv_sz);
    if (!inv_f) return;
    const char *ivn = fn->locals[iv].name;
    const char *hi_bound = hin;
    if (asc && cmp_in->sub_op == MIR_CMP_LE) {
        hi_bound = (hi_is_const && hi_const_val < INT64_MAX) ? vir_fmt(arena, "%lld", (long long)(hi_const_val + 1))
                                                             : vir_fmt(arena, "(%s + 1)", hin);
    } else if (!asc && cmp_in->sub_op == MIR_CMP_GE) {
        hi_bound = (hi_is_const && hi_const_val > INT64_MIN) ? vir_fmt(arena, "%lld", (long long)(hi_const_val - 1))
                                                             : vir_fmt(arena, "(%s - 1)", hin);
    }
    if (asc) fprintf(inv_f, "%lld <= %s && %s <= %s", (long long)lo, ivn, ivn, hi_bound);
    else fprintf(inv_f, "%s <= %s && %s <= %lld", hi_bound, ivn, ivn, (long long)lo);
    if (asc && step > 1) {
        if (lo == 0) fprintf(inv_f, " && (%s %% %lld) == 0", ivn, (long long)step);
        else fprintf(inv_f, " && ((%s - %lld) %% %lld) == 0", ivn, (long long)lo, (long long)step);
    }
    if (asc && step == 1 && !iv_is_seq_temp) {
        for (uint32_t pk = 0; pk < pfx_cnt; ++pk) {
            uint32_t bl = pfx_wrs[pk].buf_lid;
            int dup_b = 0;
            for (uint32_t j = 0; j < pk; ++j) if (pfx_wrs[j].buf_lid == bl) { dup_b = 1; break; }
            if (dup_b) continue;
            if (pfx_wrs[pk].kind == 0)
                fprintf(inv_f, " && forall(_pk in %lld..%s) %s[_pk] == %lld",
                        (long long)lo, ivn, fn->locals[bl].name, (long long)pfx_wrs[pk].cval);
            else if (pfx_wrs[pk].kind == 1)
                fprintf(inv_f, " && forall(_pk in %lld..%s) %s[_pk] == %s",
                        (long long)lo, ivn, fn->locals[bl].name, fn->locals[pfx_wrs[pk].src_lid].name);
            else if (pfx_wrs[pk].kind == 2)
                fprintf(inv_f, " && forall(_pk in %lld..%s) %s[_pk] == %s[_pk]",
                        (long long)lo, ivn, fn->locals[bl].name, fn->locals[pfx_wrs[pk].src_lid].name);
        }
    }
    if (step == 1 || step == -1) {
        for (uint32_t k = 0; k < acc_cnt; ++k) {
            if (acc_lids[k] >= lc || !pre_is_c[acc_lids[k]]) continue;
            int64_t a0 = pre_c[acc_lids[k]], d = acc_deltas[k];
            const char *an = fn->locals[acc_lids[k]].name;
            const char *diff = asc ? vir_fmt(arena, "(%s - %lld)", ivn, (long long)lo)
                                   : vir_fmt(arena, "(%lld - %s)", (long long)lo, ivn);
            if (d == 1) fprintf(inv_f, " && %s == %lld + %s", an, (long long)a0, diff);
            else if (d == -1) fprintf(inv_f, " && %s == %lld - %s", an, (long long)a0, diff);
            else if (d > 0) fprintf(inv_f, " && %s == %lld + %lld * %s", an, (long long)a0, (long long)d, diff);
            else fprintf(inv_f, " && %s == %lld - %lld * %s", an, (long long)a0, (long long)(-d), diff);
        }
    }
    fclose(inv_f);
    lp->inv_expr = arena_strdup(arena, inv_buf);
    free(inv_buf);
    lp->dec_expr = asc ? vir_fmt(arena, "%s - %s", hi_bound, ivn) : vir_fmt(arena, "%s - %s", ivn, hi_bound);
}

void find_vir_loops(Arena *arena, const MirFunc *fn, VirLoop **loops_out, uint32_t *cnt_out) {
    uint32_t nb = fn->block_count, lc = fn->local_count;
    *loops_out = NULL; *cnt_out = 0;
    if (nb == 0) return;

    /* Iterative dominator sets: dom[b * nb + d] = 1 iff d dominates b. */
    unsigned char *dom = calloc((size_t)nb * nb, 1);
    for (uint32_t b = 0; b < nb; ++b) {
        if (b == 0) dom[0 * nb + 0] = 1;
        else memset(dom + (size_t)b * nb, 1, nb);
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (uint32_t b = 1; b < nb; ++b) {
            unsigned char *cur = calloc(nb, 1);
            int has_pred = 0;
            for (uint32_t p = 0; p < nb; ++p) {
                const MirTerm *t = &fn->blocks[p].term;
                int edge = (t->kind == MIR_TERM_BR && t->target == b) ||
                           (t->kind == MIR_TERM_COND_BR && (t->target == b || t->else_target == b));
                if (!edge) continue;
                if (!has_pred) { memcpy(cur, dom + (size_t)p * nb, nb); has_pred = 1; }
                else {
                    for (uint32_t d = 0; d < nb; ++d) cur[d] &= dom[(size_t)p * nb + d];
                }
            }
            if (has_pred) cur[b] = 1;
            else memset(cur, 0, nb);
            if (memcmp(cur, dom + (size_t)b * nb, nb) != 0) {
                memcpy(dom + (size_t)b * nb, cur, nb);
                changed = 1;
            }
            free(cur);
        }
    }

    VirLoop *loops = NULL;
    uint32_t lcnt = 0;
    for (uint32_t u = 0; u < nb; ++u) {
        const MirTerm *t = &fn->blocks[u].term;
        uint32_t succ[2]; uint32_t ns = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succ[ns++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succ[ns++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succ[ns++] = t->else_target;
        }
        for (uint32_t s = 0; s < ns; ++s) {
            uint32_t h = succ[s];
            if (!dom[(size_t)u * nb + h]) continue; /* not a backedge */
            int idx = -1;
            for (uint32_t li = 0; li < lcnt; ++li)
                if (loops[li].header_bb == h) { idx = (int)li; break; }
            if (idx < 0) {
                VirLoop *nl = arena_alloc(arena, sizeof(VirLoop) * (lcnt + 1));
                if (lcnt) memcpy(nl, loops, sizeof(VirLoop) * lcnt);
                loops = nl;
                idx = (int)lcnt++;
                memset(&loops[idx], 0, sizeof(VirLoop));
                loops[idx].header_bb = h;
                loops[idx].in_loop = arena_alloc(arena, nb);
                memset(loops[idx].in_loop, 0, nb);
                loops[idx].in_loop[h] = 1;
                loops[idx].mod_locals = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memset(loops[idx].mod_locals, 0, lc);
                loops[idx].mod_meta_locals = lc ? arena_alloc(arena, lc) : NULL;
                if (lc) memset(loops[idx].mod_meta_locals, 0, lc);
                loops[idx].inv_expr = fn->blocks[h].loop_invariant_expr;
                loops[idx].dec_expr = fn->blocks[h].loop_decreases_expr;
            }
            /* Reverse DFS from u stopping at h. */
            uint32_t *stk = malloc(sizeof(uint32_t) * nb);
            uint32_t sp = 0;
            if (!loops[idx].in_loop[u]) { loops[idx].in_loop[u] = 1; stk[sp++] = u; }
            while (sp > 0) {
                uint32_t cur = stk[--sp];
                for (uint32_t p = 0; p < nb; ++p) {
                    const MirTerm *pt = &fn->blocks[p].term;
                    int edge = (pt->kind == MIR_TERM_BR && pt->target == cur) ||
                               (pt->kind == MIR_TERM_COND_BR && (pt->target == cur || pt->else_target == cur));
                    if (edge && !loops[idx].in_loop[p]) {
                        loops[idx].in_loop[p] = 1;
                        stk[sp++] = p;
                    }
                }
            }
            free(stk);
        }
    }
    free(dom);

    /* Compute mod_locals for every loop. */
    for (uint32_t li = 0; li < lcnt; ++li) {
        for (uint32_t b = 0; b < nb; ++b) {
            if (!loops[li].in_loop[b]) continue;
            const MirBlock *blk = &fn->blocks[b];
            for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
                const MirInst *in = &blk->insts[ii];
                if (in->is_ghost) continue;
                if (in->dst_local != MIR_NO_LOCAL && in->dst_local < lc) {
                    loops[li].mod_locals[in->dst_local] = 1;
                    loops[li].mod_meta_locals[in->dst_local] = 1;
                }
                if (in->has_dst_path && in->dst_path.root_local < lc) {
                    uint32_t drl = in->dst_path.root_local;
                    loops[li].mod_locals[drl] = 1;
                    int elem_only = ((in->op == MIR_OP_STORE || in->op == MIR_OP_REINIT) &&
                                     in->dst_path.proj_count == 1 &&
                                     in->dst_path.projs[0].kind == MIR_PROJ_INDEX) ||
                                    in->op == MIR_OP_SLICE_FILL ||
                                    in->op == MIR_OP_SLICE_COPY ||
                                    in->op == MIR_OP_SLICE_SORT ||
                                    in->op == MIR_OP_SIMD_STORE ||
                                    in->op == MIR_OP_SIMD_MASKED_STORE;
                    if (!elem_only) loops[li].mod_meta_locals[drl] = 1;
                }
                if (in->op == MIR_OP_CALL) {
                    for (uint32_t ai = 0; ai < in->arg_count; ++ai) {
                        if ((in->args[ai].mode == MIR_MODE_MUT || in->args[ai].mode == MIR_MODE_OUT) &&
                            in->args[ai].path.root_local < lc) {
                            loops[li].mod_locals[in->args[ai].path.root_local] = 1;
                            loops[li].mod_meta_locals[in->args[ai].path.root_local] = 1;
                        }
                    }
                }
            }
        }
    }
    /* Transitively propagate slice/borrow mutations to backing locals (VIR-C4). */
    if (lc > 0) {
        uint32_t *alias_src = arena_alloc(arena, sizeof(uint32_t) * lc);
        for (uint32_t i = 0; i < lc; ++i) alias_src[i] = MIR_NO_LOCAL;
        for (int changed_a = 1; changed_a; ) {
            changed_a = 0;
            for (uint32_t b = 0; b < nb; ++b) {
                for (uint32_t ii = 0; ii < fn->blocks[b].inst_count; ++ii) {
                    const MirInst *in = &fn->blocks[b].insts[ii];
                    if ((in->op == MIR_OP_SLICE_SUB || in->op == MIR_OP_LOAN_MUT ||
                         in->op == MIR_OP_LOAN_READ || in->op == MIR_OP_SUBVIEW) &&
                        in->dst_local != MIR_NO_LOCAL && in->dst_local < lc &&
                        in->has_src_path && in->src_path.root_local < lc) {
                        uint32_t root = in->src_path.root_local;
                        if (alias_src[in->dst_local] == MIR_NO_LOCAL) {
                            alias_src[in->dst_local] = (alias_src[root] != MIR_NO_LOCAL && alias_src[root] != in->dst_local)
                                ? alias_src[root] : root;
                            changed_a = 1;
                        }
                    }
                }
            }
        }
        for (uint32_t li = 0; li < lcnt; ++li) {
            for (int ch = 1; ch; ) {
                ch = 0;
                for (uint32_t v = 0; v < lc; ++v) {
                    if (loops[li].mod_locals[v] && alias_src[v] < lc &&
                        !loops[li].mod_locals[alias_src[v]]) {
                        loops[li].mod_locals[alias_src[v]] = 1;
                        ch = 1;
                    }
                }
            }
        }
    }
    for (uint32_t i = 0; i < lcnt; ++i)
        vir_try_synth_canon_for(arena, fn, &loops[i]);
    for (uint32_t i = 0; i < lcnt; ++i) {
        VirLoop *loop = &loops[i];
        if (!loop->inv_expr && !loop->dec_expr &&
            !mir_infer_counted_loop(arena, fn, loop->header_bb, loop->in_loop, &loop->inv_expr, &loop->dec_expr))
            mir_infer_interval_loop(arena, fn, loop->header_bb, loop->in_loop, &loop->inv_expr, &loop->dec_expr, NULL);
    }
    *loops_out = loops;
    *cnt_out = lcnt;
}

int find_loop_by_header(const VirLoop *loops, uint32_t lcnt, uint32_t b) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == b) return (int)i;
    return -1;
}

int wkyvir_find_backedge_loop(const VirLoop *loops, uint32_t lcnt, uint32_t from, uint32_t to) {
    for (uint32_t i = 0; i < lcnt; ++i)
        if (loops[i].header_bb == to && loops[i].in_loop[from]) return (int)i;
    return -1;
}

/* Topological ordering ignoring loop backedges. */
int topo_with_loops(const MirFunc *fn, const VirLoop *loops, uint32_t lcnt,
                           uint32_t *order_out, uint32_t *n_out,
                           char *err_buf, size_t err_cap) {
    uint32_t nb = fn->block_count;
    if (nb == 0) { *n_out = 0; return 1; }
    unsigned char *color = calloc(nb, 1);
    uint32_t *sb = malloc(sizeof(uint32_t) * nb);
    uint32_t *ss = malloc(sizeof(uint32_t) * nb);
    uint32_t *post = malloc(sizeof(uint32_t) * nb);
    if (!color || !sb || !ss || !post) {
        free(color); free(sb); free(ss); free(post);
        snprintf(err_buf, err_cap, "vir: out of memory in CFG walk");
        return 0;
    }
    uint32_t sp = 0, pn = 0;
    sb[sp] = 0; ss[sp] = 0; color[0] = 1; sp++;
    while (sp > 0) {
        uint32_t b = sb[sp - 1], s = ss[sp - 1];
        const MirTerm *t = &fn->blocks[b].term;
        uint32_t succ[2]; uint32_t ns = 0;
        if (t->kind == MIR_TERM_BR && t->target < nb) succ[ns++] = t->target;
        else if (t->kind == MIR_TERM_COND_BR) {
            if (t->target < nb) succ[ns++] = t->target;
            if (t->else_target < nb && t->else_target != t->target) succ[ns++] = t->else_target;
        }
        if (s < ns) {
            ss[sp - 1] = s + 1;
            uint32_t nxt = succ[s];
            if (wkyvir_find_backedge_loop(loops, lcnt, b, nxt) >= 0) continue;
            if (color[nxt] == 1) {
                free(color); free(sb); free(ss); free(post);
                snprintf(err_buf, err_cap, "vir: irreducible CFG cycle/loop in '%s' (unsupported)", fn->name);
                return 0;
            }
            if (color[nxt] == 0) {
                color[nxt] = 1; sb[sp] = nxt; ss[sp] = 0; sp++;
            }
        } else {
            color[b] = 2; post[pn++] = b; sp--;
        }
    }
    for (uint32_t i = 0; i < pn; ++i) order_out[i] = post[pn - 1 - i];
    *n_out = pn;
    free(color); free(sb); free(ss); free(post);
    return 1;
}

/* Reachability check for direct and mutual recursion in the module call graph. */
static int can_reach_func(const MirModule *mod, const MirFunc *start, const MirFunc *target,
                          const MirFunc **seen, uint32_t *seen_cnt, uint32_t seen_cap) {
    if (!mod || !start || !target) return 0;
    for (uint32_t i = 0; i < *seen_cnt; ++i)
        if (seen[i] == start) return 0;
    if (*seen_cnt < seen_cap) seen[(*seen_cnt)++] = start;
    for (uint32_t bi = 0; bi < start->block_count; ++bi) {
        const MirBlock *blk = &start->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            const MirInst *in = &blk->insts[ii];
            if (in->op != MIR_OP_CALL || !in->callee_name) continue;
            const MirFunc *c = mir_find_func(mod, in->callee_name);
            if (!c) continue;
            if (c == target) return 1;
            if (can_reach_func(mod, c, target, seen, seen_cnt, seen_cap)) return 1;
        }
    }
    return 0;
}

int vir_is_recursive_edge(const MirModule *mod, const MirFunc *caller, const MirFunc *callee) {
    if (!caller || !callee) return 0;
    if (caller == callee) return 1;
    uint32_t nf = 0;
    for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
    const MirFunc **seen = calloc(nf ? nf : 1, sizeof(*seen));
    uint32_t sc = 0;
    int r = can_reach_func(mod, callee, caller, seen, &sc, nf);
    free(seen);
    return r;
}

static const char *vir_bv_sort(Arena *arena, uint32_t w, int is_bool) {
    return is_bool ? arena_strdup(arena, "Bool") : vir_fmt(arena, "(_ BitVec %u)", w);
}

const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool) {
    if (is_bool) return arena_strdup(arena, "Bool");
    return (mode == VIR_ARITH_MATH_INT) ? arena_strdup(arena, "Int") : vir_bv_sort(arena, w, 0);
}

const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed) {
    if (mode == VIR_ARITH_MATH_INT) {
        if (is_signed) return smt_int_lit(arena, val);
        uint64_t uv = (uint64_t)val;
        if (w < 64) uv &= ((1ULL << w) - 1ULL);
        return smt_uint_lit(arena, uv);
    }
    if (w == 128u && is_signed && val < 0) {
        unsigned __int128 uv = (unsigned __int128)(__int128)val;
        char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
        while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
        return vir_fmt(arena, "(_ bv%s 128)", p);
    }
    uint64_t uv = (uint64_t)val;
    if (w < 64) uv &= ((1ULL << w) - 1ULL);
    return vir_fmt(arena, "(_ bv%llu %u)", (unsigned long long)uv, w);
}

const char *vir_const_str_inst(Arena *arena, VirArithMode mode, const MirInst *in, uint32_t w, int is_signed) {
    if (!in || !in->has_int_imm_hi)
        return vir_const_str(arena, mode, in ? in->int_imm : 0, w, is_signed);
    unsigned __int128 uv = (((unsigned __int128)in->int_imm_hi) << 64) |
                           (unsigned __int128)(uint64_t)in->int_imm;
    if (mode == VIR_ARITH_MATH_INT) {
        int neg = is_signed && ((uv >> 127) != 0);
        unsigned __int128 mag = neg ? (((unsigned __int128)0) - uv) : uv;
        char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
        if (mag == 0) *--p = '0';
        else while (mag > 0) { *--p = (char)('0' + (mag % 10u)); mag /= 10u; }
        return neg ? vir_fmt(arena, "(- %s)", p) : arena_strdup(arena, p);
    }
    char buf[48]; char *p = buf + sizeof(buf) - 1; *p = '\0';
    if (uv == 0) *--p = '0';
    else while (uv > 0) { *--p = (char)('0' + (uv % 10u)); uv /= 10u; }
    return vir_fmt(arena, "(_ bv%s %u)", p, w);
}

int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub) {
    if (op == MIR_OP_WRAP_BINOP) return 0;
    if (op == MIR_OP_UNOP && sub == MIR_UN_BNOT) return 0;
    if (op == MIR_OP_CHECKED_BINOP &&
        (sub == MIR_BIN_AND || sub == MIR_BIN_OR || sub == MIR_BIN_XOR ||
         sub == MIR_BIN_SHL || sub == MIR_BIN_SHR))
        return 0;
    return 1;
}

const char *const *vir_clone_elems(Arena *arena, const VirVal *v) {
    if (!v || !v->is_scalar_arr || !v->elems || v->array_len == 0 || v->array_len > VIR_SCALAR_ARR_MAX) return NULL;
    const char **cp = arena_alloc(arena, sizeof(*cp) * v->array_len);
    for (uint64_t k = 0; k < v->array_len; ++k) cp[k] = vir_val_get_elem(v, (uint32_t)k);
    return cp;
}

const char *vir_materialize_scalar_arr(Arena *arena, const VirVal *sv,
                                       uint32_t *seq, uint32_t *aseq,
                                       StrArr *decls, int *uses_arrays) {
    const char *base_a = vir_fmt(arena, "_ae%u", (*aseq)++);
    const char *arr_s = vir_fmt(arena, "_s%u", (*seq)++);
    if (decls) {
        const char *asort = vir_arr_sort_str(arena, sv->width, sv->is_bool);
        const char *z = sv->is_bool ? "false" : vir_fmt(arena, "(_ bv0 %u)", sv->width);
        strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)", base_a, asort));
        char *ab = NULL; size_t asz = 0;
        FILE *af = open_memstream(&ab, &asz);
        fprintf(af, "(define-fun %s () %s ", arr_s, asort);
        for (uint64_t k = 0; k < sv->array_len; ++k) fputs("(store ", af);
        fputs(base_a, af);
        for (uint64_t k = 0; k < sv->array_len; ++k)
            fprintf(af, " (_ bv%llu 64) %s)", (unsigned long long)k,
                    vir_val_get_elem(sv, (uint32_t)k) ? vir_val_get_elem(sv, (uint32_t)k) : z);
        fputc(')', af);
        fclose(af);
        strarr_push(decls, arena_strdup(arena, ab));
        free(ab);
    }
    if (uses_arrays) *uses_arrays = 1;
    return arr_s;
}

void vir_havoc_globals(Arena *arena, const MirFunc *fn, VirVal *vals, uint32_t lc,
                       VirArithMode mode, uint32_t *seq, uint32_t *aseq,
                       StrArr *decls, int *uses_arrays) {
    for (uint32_t li = 0; li < lc; ++li) {
        if (!fn->locals[li].is_global) continue;
        VirVal *gv = &vals[li];
        if (!gv->valid) continue;
        if (gv->is_scalar_arr) {
            const char *hv = vir_fmt(arena, "_ghv%u", (*seq)++);
            VirVal nv = vir_val_clone_elems_copy(arena, gv);
            nv.sym = hv;
            for (uint64_t k = 0; k < nv.array_len; ++k) {
                nv.elems[k] = vir_fmt(arena, "_ae%u", (*aseq)++);
                if (decls)
                    strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                               nv.elems[k], vir_sort_str(arena, mode, nv.width, nv.is_bool)));
            }
            *gv = nv;
        } else if (gv->is_array && !gv->is_opaque_elem) {
            const char *hv = vir_fmt(arena, "_ghv%u", (*seq)++);
            if (decls)
                strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                           hv, vir_arr_sort_str(arena, gv->width, gv->is_bool)));
            gv->sym = hv;
            if (uses_arrays) *uses_arrays = 1;
        } else if (!gv->is_slice && !gv->is_struct && !gv->is_enum && !gv->is_result && !gv->is_option && !gv->is_vec) {
            const char *hv = vir_fmt(arena, "_ghv%u", (*seq)++);
            if (decls)
                strarr_push(decls, vir_fmt(arena, "(declare-const %s %s)",
                                           hv, vir_sort_str(arena, mode, gv->width, gv->is_bool)));
            gv->sym = hv;
        } else {
            memset(gv, 0, sizeof(*gv));
        }
    }
}

const char *vir_bv_coerce(Arena *arena, const VirVal *v, uint32_t dst_w, int dst_bool) {
    if (!v || !v->valid || v->is_float || v->is_array || v->is_slice || v->is_struct || v->is_result || v->is_option)
        return NULL;
    if (dst_bool) return v->is_bool ? v->sym : NULL;
    if (v->is_bool) return NULL;
    if (v->width == dst_w) return v->sym;
    if (v->width < dst_w)
        return vir_fmt(arena, "((_ %s %u) %s)", v->is_signed ? "sign_extend" : "zero_extend",
                       dst_w - v->width, v->sym);
    return vir_fmt(arena, "((_ extract %u 0) %s)", dst_w - 1u, v->sym);
}

const char *vir_slice_endpoint64(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *p) {
    if (!p || p->proj_count > 0 || p->root_local >= lc || !vals[p->root_local].valid) return NULL;
    const VirVal *v = &vals[p->root_local];
    if (v->is_bool || v->is_float || v->is_array || v->is_slice || v->is_struct || v->is_result || v->is_option)
        return NULL;
    if (v->width == 64u) return v->sym;
    if (v->width < 64u)
        return vir_fmt(arena, "((_ %s %u) %s)", v->is_signed ? "sign_extend" : "zero_extend",
                       64u - v->width, v->sym);
    return vir_fmt(arena, "((_ extract 63 0) %s)", v->sym);
}

static const char *vir_slice_clamp64(Arena *arena, const char *val, const char *limit, int is_unsigned) {
    const char *zero = "(_ bv0 64)";
    if (is_unsigned)
        return vir_fmt(arena, "(ite (bvugt %s %s) %s %s)", val, limit, limit, val);
    return vir_fmt(arena, "(ite (bvslt %s %s) %s (ite (bvsgt %s %s) %s %s))",
                   val, zero, zero, val, limit, limit, val);
}

int vir_resolve_dyn_range(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *rng_path,
                          const char *base, int is_clamp, int is_vec,
                          const char **lo_out, const char **end_out,
                          const char **bounds_out, const char **has_step_out,
                          const char **step_out, const char **removed_out) {
    if (!rng_path || rng_path->proj_count > 0 || rng_path->root_local >= lc || !base) return 0;
    const VirVal *rv = &vals[rng_path->root_local];
    if (!rv->valid || !rv->is_struct || !rv->st || rv->st->field_count < 4) return 0;
    for (uint32_t fi = 0; fi < 4; ++fi)
        if (!rv->elems[fi] || !rv->elems[fi][0]) return 0;
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *rs = rv->elems[0], *re = rv->elems[1], *rstep = rv->elems[2], *rf = rv->elems[3];
    const char *has_s = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_START, zero);
    const char *has_e = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_END, zero);
    const char *s_rel = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_START_FROM_END, zero);
    const char *e_rel = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_END_FROM_END, zero);
    const char *is_inc = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_INCLUSIVE, zero);
    const char *is_cnt = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_COUNT, zero);
    const char *has_step = vir_fmt(arena, "(not (= (bvand %s (_ bv%u 64)) %s))", rf, MIR_SLICE_STEP, zero);
    const char *non_unit_step = vir_fmt(arena, "(and %s (not (= %s %s)))", has_step, rstep, one);
    const char *zero_step = vir_fmt(arena, "(and %s (= %s %s))", has_step, rstep, zero);
    const char *u_lo = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_s, rf, MIR_SLICE_UNSIGNED_START, zero);
    const char *u_hi = vir_fmt(arena, "(and %s (not (= (bvand %s (_ bv%u 64)) %s)))", has_e, rf, MIR_SLICE_UNSIGNED_END, zero);
    const char *lo0 = vir_fmt(arena, "(ite %s %s %s)", has_s, rs, zero);
    const char *hi0 = vir_fmt(arena, "(ite %s %s %s)", has_e, re, base);
    const char *s_ok = vir_fmt(arena, "(=> %s (bvule %s %s))", s_rel, lo0, base);
    const char *s_off = is_clamp
        ? vir_fmt(arena, "(ite %s %s %s)", u_lo, vir_slice_clamp64(arena, lo0, base, 1), vir_slice_clamp64(arena, lo0, base, 0))
        : lo0;
    const char *lo = vir_fmt(arena, "(ite %s (bvsub %s %s) %s)", s_rel, base, s_off, lo0);
    const char *u_lo_abs = vir_fmt(arena, "(and %s (not %s))", u_lo, s_rel);
    const char *e_ok = vir_fmt(arena, "(=> %s (bvule %s %s))", e_rel, hi0, base);
    const char *hi_abs = is_clamp
        ? vir_fmt(arena, "(ite %s (ite (and (not %s) (bvslt %s %s)) %s (ite (ite %s (bvugt %s %s) (bvsgt %s %s)) (_ bv18446744073709551615 64) (bvsub %s %s))) %s)",
                  e_rel, u_hi, hi0, zero, base, u_hi, hi0, base, hi0, base, base, hi0, hi0)
        : vir_fmt(arena, "(ite %s (bvsub %s %s) %s)", e_rel, base, hi0, hi0);
    const char *u_hi_abs = vir_fmt(arena, "(and %s (not %s))", u_hi, e_rel);
    if (is_clamp) {
        lo = vir_fmt(arena, "(ite %s %s %s)", u_lo_abs, vir_slice_clamp64(arena, lo, base, 1), vir_slice_clamp64(arena, lo, base, 0));
        const char *avail = vir_fmt(arena, "(bvsub %s %s)", base, lo);
        const char *hi_cnt = vir_fmt(arena, "(bvadd %s (ite %s %s %s))", lo, u_hi_abs,
                                     vir_slice_clamp64(arena, hi_abs, avail, 1), vir_slice_clamp64(arena, hi_abs, avail, 0));
        const char *below = vir_fmt(arena, "(ite %s (bvult %s %s) (bvslt %s %s))", u_hi_abs, hi_abs, base, hi_abs, base);
        const char *hi_adj = vir_fmt(arena, "(ite (and %s %s) (bvadd %s %s) %s)", is_inc, below, hi_abs, one, hi_abs);
        const char *hi_rng = vir_fmt(arena, "(ite %s %s %s)", u_hi_abs,
                                     vir_slice_clamp64(arena, hi_adj, base, 1), vir_slice_clamp64(arena, hi_adj, base, 0));
        hi_rng = vir_fmt(arena, "(ite (bvult %s %s) %s %s)", hi_rng, lo, lo, hi_rng);
        *lo_out = lo;
        *end_out = vir_fmt(arena, "(ite %s %s %s)", is_cnt, hi_cnt, hi_rng);
        *bounds_out = is_vec == 1 ? vir_fmt(arena, "(not %s)", non_unit_step)
                    : is_vec == 2 ? vir_fmt(arena, "(not %s)", zero_step) : "true";
    } else {
        const char *avail = vir_fmt(arena, "(bvsub %s %s)", base, lo);
        const char *cnt_ok = vir_fmt(arena, "(bvule %s %s)", hi_abs, avail);
        const char *inc_ok = vir_fmt(arena, "(and (bvult %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *exc_ok = vir_fmt(arena, "(and (bvule %s %s) (bvule %s %s))", hi_abs, base, lo, hi_abs);
        const char *hi_ok = vir_fmt(arena, "(ite %s %s (ite %s %s %s))", is_cnt, cnt_ok, is_inc, inc_ok, exc_ok);
        const char *end_v = vir_fmt(arena, "(ite %s (bvadd %s %s) (ite %s (bvadd %s %s) %s))",
                                    is_cnt, lo, hi_abs, is_inc, hi_abs, one, hi_abs);
        const char *b = vir_fmt(arena, "(and %s %s (bvule %s %s) %s)", s_ok, e_ok, lo, base, hi_ok);
        *lo_out = lo;
        *end_out = end_v;
        *bounds_out = is_vec == 1 ? vir_fmt(arena, "(and %s (not %s))", b, non_unit_step)
                    : is_vec == 2 ? vir_fmt(arena, "(and %s (not %s))", b, zero_step) : b;
    }
    if (removed_out) {
        const char *span = vir_fmt(arena, "(bvsub %s %s)", *end_out, *lo_out);
        const char *mag = vir_fmt(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", rstep, zero, rstep, rstep);
        const char *safe_mag = vir_fmt(arena, "(ite (= %s %s) %s %s)", mag, zero, one, mag);
        const char *strided = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                      span, zero, zero, one, span, one, safe_mag);
        *removed_out = vir_fmt(arena, "(ite %s %s %s)", non_unit_step, strided, span);
    }
    if (has_step_out) *has_step_out = non_unit_step;
    if (step_out) *step_out = rstep;
    return 1;
}

int vir_resolve_slice_sub_bounds_ex(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                    const char *base, const char *utf8_bytes,
                                    const char **lo_out, const char **len_out,
                                    const char **step_out, const char **bounds_out,
                                    int *exact_out, char *err_buf, size_t err_cap) {
    unsigned flags = (unsigned)in->int_imm;
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *lo = NULL, *end = NULL, *bounds = NULL, *step_s = NULL;
    int exact = 1;
    if (step_out) *step_out = NULL;
    if (flags & MIR_SLICE_DYN_RANGE) {
        const char *dhstep = NULL;
        if (!in->has_src2_path ||
            !vir_resolve_dyn_range(arena, vals, lc, &in->src2_path, base,
                                   (flags & MIR_SLICE_CLAMP) != 0, 0,
                                   &lo, &end, &bounds, &dhstep, &step_s, NULL)) {
            snprintf(err_buf, err_cap, "vir: unmodeled dynamic range in slice_sub");
            return 0;
        }
        if (!(flags & MIR_SLICE_STEP)) {
            bounds = vir_fmt(arena, "(and %s (not %s))", bounds, dhstep);
            step_s = NULL;
        }
    } else {
        int unsigned_lo = (flags & MIR_SLICE_UNSIGNED_START) != 0;
        int unsigned_hi = (flags & MIR_SLICE_UNSIGNED_END) != 0;
        lo = (flags & MIR_SLICE_START)
            ? (in->has_src2_path ? vir_slice_endpoint64(arena, vals, lc, &in->src2_path) : NULL)
            : zero;
        const char *hi = (flags & MIR_SLICE_END)
            ? (in->arg_count >= 1 ? vir_slice_endpoint64(arena, vals, lc, &in->args[0].path) : NULL)
            : base;
        if (!lo || !hi) {
            snprintf(err_buf, err_cap, "vir: unmodeled slice_sub endpoint");
            return 0;
        }
        const char *lo_ok = "true", *hi_ok = "true";
        int inclusive = (flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) ==
                        (MIR_SLICE_INCLUSIVE | MIR_SLICE_END);
        if (flags & MIR_SLICE_START_FROM_END) {
            lo_ok = vir_fmt(arena, "(bvule %s %s)", lo, base);
            const char *offset = (flags & MIR_SLICE_CLAMP) ? vir_slice_clamp64(arena, lo, base, unsigned_lo) : lo;
            lo = vir_fmt(arena, "(bvsub %s %s)", base, offset);
            unsigned_lo = 0;
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            hi_ok = vir_fmt(arena, "(bvule %s %s)", hi, base);
            const char *from_end = vir_fmt(arena, "(bvsub %s %s)", base, hi);
            if (flags & MIR_SLICE_CLAMP) {
                const char *below = unsigned_hi ? "false" : vir_fmt(arena, "(bvslt %s %s)", hi, zero);
                hi = vir_fmt(arena, "(ite %s %s (ite (%s %s %s) (_ bv18446744073709551615 64) %s))",
                             below, base, unsigned_hi ? "bvugt" : "bvsgt", hi, base, from_end);
            } else {
                hi = from_end;
            }
            unsigned_hi = 0;
        }
        if (flags & MIR_SLICE_CLAMP) {
            lo = vir_slice_clamp64(arena, lo, base, unsigned_lo);
            if (flags & MIR_SLICE_COUNT) {
                const char *available = vir_fmt(arena, "(bvsub %s %s)", base, lo);
                end = vir_fmt(arena, "(bvadd %s %s)", lo, vir_slice_clamp64(arena, hi, available, unsigned_hi));
            } else {
                if (inclusive)
                    hi = vir_fmt(arena, "(ite (%s %s %s) (bvadd %s %s) %s)",
                                 unsigned_hi ? "bvult" : "bvslt", hi, base, hi, one, hi);
                hi = vir_slice_clamp64(arena, hi, base, unsigned_hi);
                end = vir_fmt(arena, "(ite (bvult %s %s) %s %s)", hi, lo, lo, hi);
            }
            bounds = "true";
        } else if (flags & MIR_SLICE_COUNT) {
            bounds = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                             lo_ok, lo, base, hi, base, lo);
            end = vir_fmt(arena, "(bvadd %s %s)", lo, hi);
        } else {
            bounds = vir_fmt(arena, "(and %s %s (bvule %s %s) (%s %s %s))",
                             lo_ok, hi_ok, lo, hi, inclusive ? "bvult" : "bvule", hi, base);
            end = inclusive ? vir_fmt(arena, "(bvadd %s %s)", hi, one) : hi;
        }
        if (flags & MIR_SLICE_STEP) {
            if (in->arg_count == 0) {
                snprintf(err_buf, err_cap, "vir: missing step operand in slice_sub");
                return 0;
            }
            step_s = vir_slice_endpoint64(arena, vals, lc, &in->args[in->arg_count - 1].path);
            if (!step_s) {
                snprintf(err_buf, err_cap, "vir: unmodeled step operand in slice_sub");
                return 0;
            }
        }
    }
    const char *length = (!strcmp(lo, zero) && !strcmp(end, base))
        ? base : vir_fmt(arena, "(bvsub %s %s)", end, lo);
    if (in->cast_type)
        bounds = vir_fmt(arena, "(and %s (= %s (_ bv%llu 64)))",
                         bounds, length, (unsigned long long)in->cast_type->array_len);
    if (flags & MIR_SLICE_UTF8) {
        exact = (utf8_bytes != NULL);
        bounds = vir_fmt(arena, "(and %s %s %s)", bounds,
                         vir_utf8_boundary_pred(arena, utf8_bytes, lo, base),
                         (flags & MIR_SLICE_ELEMENT) ? "true"
                                                     : vir_utf8_boundary_pred(arena, utf8_bytes, end, base));
    }
    if ((flags & MIR_SLICE_STEP) && step_s) {
        const char *mag = vir_fmt(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", step_s, zero, step_s, step_s);
        bounds = vir_fmt(arena, "(and %s (not (= %s %s)))", bounds, step_s, zero);
        length = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                         length, zero, zero, one, length, one, mag);
        if (step_out) *step_out = step_s;
    }
    *lo_out = lo;
    *len_out = length;
    *bounds_out = bounds;
    if (exact_out) *exact_out = exact;
    return 1;
}

int vir_resolve_slice_sub_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                 const char *base, const char **lo_out, const char **len_out,
                                 const char **bounds_out, char *err_buf, size_t err_cap) {
    return vir_resolve_slice_sub_bounds_ex(arena, in, vals, lc, base, NULL,
                                           lo_out, len_out, NULL, bounds_out, NULL, err_buf, err_cap);
}

int vir_resolve_vec_edit_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                const char *vlen, const char *vcap, const char *added,
                                unsigned kind, unsigned flags,
                                const char **lo_out, const char **hi_out,
                                const char **step_out, const char **has_step_out,
                                const char **new_len_out, const char **bounds_out,
                                const char **fits_cap_out) {
    if (!vlen || !vcap || !added) return 0;
    const char *zero = "(_ bv0 64)";
    const char *one = "(_ bv1 64)";
    const char *lo = NULL, *hi = NULL, *step_s = NULL, *has_step = "false", *bounds = NULL, *rem = NULL;
    if (flags & MIR_SLICE_DYN_RANGE) {
        const char *drem = NULL;
        if (in->arg_count != 1 ||
            !vir_resolve_dyn_range(arena, vals, lc, &in->args[0].path, vlen, 0,
                                   kind == MIR_VEC_DRAIN ? 2 : 1,
                                   &lo, &hi, &bounds, &has_step, &step_s, &drem))
            return 0;
        rem = (kind == MIR_VEC_DRAIN && drem)
            ? vir_fmt(arena, "(bvsub %s %s)", vlen, drem)
            : vir_fmt(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
    } else {
        unsigned next_arg = 0;
        lo = (flags & MIR_SLICE_START) && next_arg < in->arg_count
            ? vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path)
            : (kind == MIR_VEC_EXTEND ? vlen : zero);
        hi = (flags & MIR_SLICE_END) && next_arg < in->arg_count
            ? vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path)
            : vlen;
        if (flags & MIR_SLICE_STEP) {
            if (next_arg >= in->arg_count) return 0;
            step_s = vir_slice_endpoint64(arena, vals, lc, &in->args[next_arg++].path);
            if (!step_s) return 0;
            has_step = vir_fmt(arena, "(not (= %s %s))", step_s, one);
        }
        if (!lo || !hi) return 0;
        const char *ok_parts = "true";
        if (flags & MIR_SLICE_START_FROM_END) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s))", ok_parts, lo, vlen);
            lo = vir_fmt(arena, "(bvsub %s %s)", vlen, lo);
        }
        if (flags & MIR_SLICE_END_FROM_END) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s))", ok_parts, hi, vlen);
            hi = vir_fmt(arena, "(bvsub %s %s)", vlen, hi);
        }
        if (kind == MIR_VEC_INSERT) hi = lo;
        if (flags & MIR_SLICE_COUNT) {
            ok_parts = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s (bvsub %s %s)))",
                               ok_parts, lo, vlen, hi, vlen, lo);
            hi = vir_fmt(arena, "(bvadd %s %s)", lo, hi);
        } else if ((flags & (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) == (MIR_SLICE_INCLUSIVE | MIR_SLICE_END)) {
            ok_parts = vir_fmt(arena, "(and %s (bvult %s %s) (bvule %s %s))",
                               ok_parts, hi, vlen, lo, hi);
            hi = vir_fmt(arena, "(bvadd %s %s)", hi, one);
        }
        if (step_s) {
            if (kind == MIR_VEC_DRAIN) {
                const char *step_nz = vir_fmt(arena, "(distinct %s %s)", step_s, zero);
                const char *abs_step = vir_fmt(arena, "(ite (bvslt %s %s) (bvneg %s) %s)", step_s, zero, step_s, step_s);
                const char *span = vir_fmt(arena, "(bvsub %s %s)", hi, lo);
                const char *removed = vir_fmt(arena, "(ite (= %s %s) %s (bvadd %s (bvudiv (bvsub %s %s) %s)))",
                                              lo, hi, zero, one, span, one, abs_step);
                ok_parts = vir_fmt(arena, "(and %s %s)", ok_parts, step_nz);
                rem = vir_fmt(arena, "(bvsub %s %s)", vlen, removed);
            } else {
                ok_parts = vir_fmt(arena, "(and %s (= %s %s))", ok_parts, step_s, one);
            }
        }
        bounds = vir_fmt(arena, "(and %s (bvule %s %s) (bvule %s %s))",
                         ok_parts, lo, hi, hi, vlen);
        if (!rem) rem = vir_fmt(arena, "(bvsub %s (bvsub %s %s))", vlen, hi, lo);
    }
    const char *new_len = (kind == MIR_VEC_DRAIN) ? rem : vir_fmt(arena, "(bvadd %s %s)", rem, added);
    const char *no_wrap = (kind == MIR_VEC_DRAIN) ? "true" : vir_fmt(arena, "(bvuge %s %s)", new_len, rem);
    const char *fits_cap = vir_fmt(arena, "(and %s %s (bvule %s %s))", bounds, no_wrap, new_len, vcap);
    *lo_out = lo; *hi_out = hi;
    *step_out = step_s; *has_step_out = has_step;
    *new_len_out = new_len; *bounds_out = bounds;
    *fits_cap_out = fits_cap;
    return 1;
}

static int vir_struct_inv_runtime_evaluable(Arena *arena, const MirModule *mod,
                                            const MirStruct *s, int depth) {
    if (!s || depth > 32 || s->is_opaque) return 1;
    if (s->inv_expr && s->inv_expr[0]) {
        DxVar *vars = s->field_count ? arena_alloc(arena, sizeof(*vars) * s->field_count) : NULL;
        uint32_t vc = 0;
        for (uint32_t fi = 0; fi < s->field_count; ++fi) {
            DxSort fs;
            if (!dx_sort_from_mir_type(s->fields[fi].type, 0, &fs)) continue;
            vars[vc++] = (DxVar){ .name = s->fields[fi].name, .sort = fs, .mir_type = s->fields[fi].type };
        }
        DxNode *inv = NULL;
        int esc = 0;
        char err[256] = "";
        if (!dx_parse_and_check(arena, mod, s->inv_expr, vars, vc, 0, 0, 1, &inv, NULL, &esc, err, sizeof(err)) ||
            !dx_node_runtime_evaluable(inv, 0))
            return 0;
    }
    for (uint32_t fi = 0; fi < s->field_count; ++fi) {
        const MirType *ft = s->fields[fi].type;
        if (ft && ft->kind == MIR_TY_STRUCT) {
            if (!vir_struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, ft->name), depth + 1))
                return 0;
        }
    }
    return 1;
}

int vir_resolve_proj_val(Arena *arena, const MirModule *mod,
                         const VirVal *root, const MirPath *path, VirVal *out) {
    if (!mod || !root || !path || !out || !root->valid || !root->is_struct || !root->st) return 0;
    if (path->proj_count == 0) return 0;
    for (uint32_t pk = 0; pk < path->proj_count; ++pk)
        if (path->projs[pk].kind != MIR_PROJ_FIELD) return 0;
    uint32_t loff = 0, lcnt_f = 0;
    const MirType *fty = NULL;
    if (!vir_struct_proj_leaf_range(mod, root->st, path->projs, path->proj_count,
                                    &loff, &lcnt_f, &fty))
        return 0;
    if (lcnt_f == 1 && vir_scalar_info_ex(fty, NULL, NULL, NULL, NULL)) {
        const char *lsym = vir_val_get_elem(root, loff);
        if (!lsym) return 0;
        uint32_t fw = 0; int fsgn = 0, fib = 0, fisf = 0;
        vir_scalar_info_ex(fty, &fw, &fsgn, &fib, &fisf);
        *out = (VirVal){ .sym = lsym, .width = fw, .is_signed = fsgn,
                         .is_bool = fib, .is_float = fisf, .valid = 1 };
        return 1;
    }
    if (lcnt_f == 1 && vir_array_info(fty, NULL, NULL, NULL, NULL)) {
        const char *lsym = vir_val_get_elem(root, loff);
        if (!lsym) return 0;
        uint64_t alen = 0; uint32_t ew = 0; int esgn = 0, eb = 0;
        vir_array_info(fty, &alen, &ew, &esgn, &eb);
        *out = (VirVal){ .sym = lsym, .width = ew, .is_signed = esgn, .is_bool = eb,
                         .is_array = 1, .array_len = alen, .valid = 1 };
        return 1;
    }
    if (lcnt_f == 1 && (vir_slice_info(fty, NULL, NULL, NULL) ||
                        vir_stride_info(fty, NULL, NULL, NULL) ||
                        vir_vec_info(fty, NULL, NULL, NULL))) {
        const VirVal *sv = vir_val_get_sub_val(root, loff);
        if (!sv) return 0;
        *out = *sv;
        return 1;
    }
    if (fty && fty->kind == MIR_TY_STRUCT && fty->name) {
        const MirStruct *sub = mir_find_struct(mod, fty->name);
        if (!sub) return 0;
        VirVal sv = { .sym = vir_fmt(arena, "%s__p%u", root->sym ? root->sym : "st", loff),
                      .is_struct = 1, .st = sub, .st_mod = mod, .valid = 1 };
        vir_val_alloc_elems(arena, &sv, lcnt_f);
        for (uint32_t k = 0; k < lcnt_f; ++k) {
            const char *es = vir_val_get_elem(root, loff + k);
            if (!es) return 0;
            sv.elems[k] = es;
        }
        *out = sv;
        return 1;
    }
    return 0;
}

int vir_func_eff_no_abort(const MirModule *mod, const MirFunc *fn) {
    if (!fn) return 0;
    if (fn->assurance.is_no_abort || (mod && mod->verify_all)) return 1;
    if (!mod || !fn->name) return 0;
    uint32_t nf = 0;
    for (const MirFunc *f = mod->funcs; f; f = f->next) nf++;
    if (nf == 0) return 0;
    const MirFunc **fns = calloc(nf, sizeof(*fns));
    unsigned char *vis = calloc(nf, 1);
    uint32_t *q = calloc(nf, sizeof(*q));
    if (!fns || !vis || !q) { free(fns); free(vis); free(q); return 0; }
    uint32_t idx = 0, qh = 0, qt = 0, target = UINT32_MAX;
    for (const MirFunc *f = mod->funcs; f; f = f->next) {
        fns[idx] = f;
        if (f == fn) target = idx;
        if (!f->is_extern && !f->assurance.is_spec_fn && !f->assurance.is_math_fn &&
            f->assurance.is_no_abort) {
            vis[idx] = 1;
            q[qt++] = idx;
        }
        idx++;
    }
    int found = 0;
    while (qh < qt) {
        uint32_t u = q[qh++];
        if (u == target) { found = 1; break; }
        const MirFunc *cf = fns[u];
        for (uint32_t bi = 0; bi < cf->block_count; ++bi) {
            const MirBlock *b = &cf->blocks[bi];
            for (uint32_t ii = 0; ii < b->inst_count; ++ii) {
                const MirInst *in = &b->insts[ii];
                if (in->is_ghost || in->op != MIR_OP_CALL || !in->callee_name) continue;
                for (uint32_t vi = 0; vi < nf; ++vi) {
                    if (!vis[vi] && fns[vi]->name && strcmp(fns[vi]->name, in->callee_name) == 0) {
                        vis[vi] = 1;
                        q[qt++] = vi;
                    }
                }
            }
        }
        for (const MirStruct *s = mod->structs; s; s = s->next) {
            if (s->destructor && s->destructor->name && mir_func_may_drop_struct(mod, cf, s)) {
                for (uint32_t vi = 0; vi < nf; ++vi) {
                    if (!vis[vi] && fns[vi]->name && strcmp(fns[vi]->name, s->destructor->name) == 0) {
                        vis[vi] = 1;
                        q[qt++] = vi;
                    }
                }
            }
        }
    }
    free(fns); free(vis); free(q);
    return found;
}

int vir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn) {
    if (!mod || !fn) return 1;
    if (fn->requires_expr && fn->requires_expr[0]) {
        DxVar *vars = fn->param_count ? arena_alloc(arena, sizeof(*vars) * fn->param_count) : NULL;
        uint32_t vc = 0;
        for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
            DxSort ps;
            if (!dx_sort_from_mir_type(fn->params[pi].type, 0, &ps)) continue;
            vars[vc++] = (DxVar){ .name = fn->params[pi].name, .sort = ps, .mir_type = fn->params[pi].type };
        }
        DxNode *req = NULL;
        int esc = 0;
        char err[256] = "";
        if (!dx_parse_and_check(arena, mod, fn->requires_expr, vars, vc, 0, 0, 1, &req, NULL, &esc, err, sizeof(err)) ||
            !dx_node_runtime_evaluable(req, 0))
            return 0;
    }
    for (uint32_t pi = 0; pi < fn->param_count; ++pi) {
        if (fn->params[pi].mode == MIR_MODE_OUT) continue;
        const MirType *pt = fn->params[pi].type;
        int wdepth = 0;
        while (pt && (pt->kind == MIR_TY_VIEW_REF || pt->kind == MIR_TY_OWNER || pt->kind == MIR_TY_HEAP) && wdepth++ < 32)
            pt = pt->inner;
        if (pt && pt->kind == MIR_TY_STRUCT) {
            if (!vir_struct_inv_runtime_evaluable(arena, mod, mir_find_struct(mod, pt->name), 0))
                return 0;
        } else if (pt && (pt->kind == MIR_TY_ARRAY || pt->kind == MIR_TY_VIEW_SLICE || pt->kind == MIR_TY_VEC) &&
                   pt->inner && mir_type_has_inv(mod, pt)) {
            return 0;
        }
    }
    return 1;
}

