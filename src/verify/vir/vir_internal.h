#pragma once
/* Auto-split internal header for src/verify/vir.c (verbatim declarations). */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include "still/vir.h"
#include "still/alethe_carcara.h"
#include "still/delta_expr.h"
#include "support/sha256.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define VIR_SCALAR_ARR_MAX 16u

typedef struct VirVal_s {
    const char *sym;
    uint32_t width;
    int is_signed;
    int is_bool;
    int is_float;
    int is_array;
    int is_scalar_arr;
    int is_slice;
    int is_opaque_elem;
    int is_stride;
    int is_vec;
    const char *slice_len;
    const char *slice_base;
    const char *stride_step;
    const char *vec_cap;
    uint32_t slice_src_local; /* backing local for subslice views, or MIR_NO_LOCAL */
    const char *sub_lo;       /* offset relative to backing local at subslice creation */
    int is_full_sub;          /* 1 iff subslice covers [0, backing.len) */
    int is_struct;
    const MirStruct *st;
    const MirModule *st_mod;
    int is_result;
    int is_option;
    int is_enum;
    const MirEnum *en;
    const char *res_ok;
    uint32_t ok_w;
    int ok_sgn;
    int ok_bool;
    const struct VirVal_s *ok_val;
    const char *res_err;
    uint32_t err_w;
    int err_sgn;
    int err_bool;
    const struct VirVal_s *err_val;
    uint64_t array_len;
    const char **elems;       /* dynamic slot array: scalarized array, struct fields, or enum payload */
    struct VirVal_s *elem_vals; /* optional parallel sub-VirVal array for slice/vec/stride struct leaves */
    uint32_t elem_count;
    int valid;
} VirVal;
typedef struct {
    uint32_t from_bb;
    const char *pc;
    uint32_t assume;
    VirVal *vals;
} VirEdge;
typedef struct {
    VirObligation *items;
    uint32_t count;
    uint32_t cap;
} VirObVec;
typedef struct {
    const char **items;
    uint32_t count;
    uint32_t cap;
} StrArr;
/* --- Natural-loop analysis (dominators + backedges + mod_locals) --- */
typedef struct {
    uint32_t header_bb;
    unsigned char *in_loop;    /* [nb] */
    unsigned char *mod_locals; /* [lc] */
    unsigned char *mod_meta_locals; /* [lc]: 1 iff slice/vec len/base/cap may change */
    const char *inv_expr;
    const char *dec_expr;
    const char *entry_dec_smt;
    const char *const *entry_dec_parts;
    uint32_t entry_dec_count;
    uint32_t dec_w;
    uint32_t synth_var_lids[2];
    uint32_t synth_var_count;
    int dec_checked;
} VirLoop;

/* Cross-unit internal linkage declarations. */
void add_ob(Arena *arena, VirObVec *obs, const MirFunc *fn, const char mir_sha[65],
                   uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                   uint32_t width, int is_signed, uint32_t line, uint32_t col,
                   VirObKind kind, const char *operands_sig, const char *pc,
                   const VirVal *entry_vals, const VirVal *cur_vals,
                   const char *pred, uint32_t assume_mask);
void add_ob_lim(Arena *arena, VirObVec *obs, uint32_t decl_limit,
                       const MirFunc *fn, const char mir_sha[65],
                       uint32_t bi, uint32_t ii, MirOpcode op, MirSubOp sub,
                       uint32_t width, int is_signed, uint32_t line, uint32_t col,
                       VirObKind kind, const char *operands_sig, const char *pc,
                       const VirVal *entry_vals, const VirVal *cur_vals,
                       const char *pred, uint32_t assume_mask);
int build_env_subst(Arena *arena, const MirFunc *fn, const VirVal *vals,
                           int include_all_locals,
                           const char *ret_sym, int has_ret,
                           const char *const *post_syms,
                           VirArithMode mode,
                           DxVar **vars_out, uint32_t *vc_out,
                           DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_loop(Arena *arena, const MirFunc *fn, const VirVal *vals,
                         const VirLoop *lp, VirArithMode mode,
                         DxVar **vars_out, uint32_t *vc_out,
                         DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_res_val(Arena *arena, const MirFunc *fn, const VirVal *vals,
                            int include_all_locals,
                            const char *ret_sym, int has_ret,
                            const VirVal *ret_val,
                            const MirType *ret_ty_override,
                            const char *const *post_syms,
                            const VirVal *post_vals,
                            VirArithMode mode,
                            DxVar **vars_out, uint32_t *vc_out,
                            DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_res(Arena *arena, const MirFunc *fn, const VirVal *vals,
                        int include_all_locals,
                        const char *ret_sym, int has_ret,
                        const MirType *ret_ty_override,
                        const char *const *post_syms,
                        const VirVal *post_vals,
                        VirArithMode mode,
                        DxVar **vars_out, uint32_t *vc_out,
                        DxSubst **subs_out, uint32_t *sc_out);
int build_env_subst_ex(Arena *arena, const MirFunc *fn, const VirVal *vals,
                              int include_all_locals,
                              const char *ret_sym, int has_ret,
                              const char *const *post_syms,
                              const VirVal *post_vals,
                              VirArithMode mode,
                              DxVar **vars_out, uint32_t *vc_out,
                              DxSubst **subs_out, uint32_t *sc_out);
int check_no_ghost_leak(const MirFunc *fn, const MirInst *in, uint32_t lc,
                               char *err_buf, size_t err_cap);
void compute_state_digest(uint32_t lc, const VirVal *entry_vals, const VirVal *cur_vals,
                                 char out_hex[65]);
int wkyvir_find_backedge_loop(const VirLoop *loops, uint32_t lcnt, uint32_t from, uint32_t to);
int find_loop_by_header(const VirLoop *loops, uint32_t lcnt, uint32_t b);
void find_vir_loops(Arena *arena, const MirFunc *fn, VirLoop **loops_out, uint32_t *cnt_out);
const char *indep_arith_pred(Arena *arena, VirArithMode mode,
                                    MirSubOp sub, uint32_t w, int sgn,
                                    const char *ls, const char *rs,
                                    uint32_t src_w, int src_sgn,
                                    VirObKind kind);
void int_bounds_signed(uint32_t w, int64_t *lo, int64_t *hi);
uint64_t int_max_unsigned(uint32_t w);
const char *measure_ge0(Arena *arena, VirArithMode mode, const char *m);
const char *measure_lt(Arena *arena, VirArithMode mode, const char *next_m, const char *cur_m);
int wkyvir_mir_func_may_fault(const MirFunc *fn);
void push_vir_edge(Arena *arena, VirEdge **arr, uint32_t *cnt, uint32_t *cap,
                          uint32_t dst, uint32_t from_bb, const char *pc, uint32_t assume,
                          uint32_t lc, const VirVal *vals);
const char *smt_int_lit(Arena *arena, int64_t v);
const char *smt_uint_lit(Arena *arena, uint64_t v);
const char *vir_smt_signed_min(Arena *arena, uint32_t w);
const char *vir_smt_signed_max(Arena *arena, uint32_t w);
const char *vir_smt_unsigned_max(Arena *arena, uint32_t w);
const char *vir_bv_min_signed_str(Arena *arena, uint32_t w);
const char *vir_bv_all_ones_str(Arena *arena, uint32_t w);
void strarr_push(StrArr *v, const char *s);
int topo_with_loops(const MirFunc *fn, const VirLoop *loops, uint32_t lcnt,
                           uint32_t *order_out, uint32_t *n_out,
                           char *err_buf, size_t err_cap);
const char *vir_arr_sort_str(Arena *arena, uint32_t ew, int ebool);
int vir_array_info(const MirType *ty, uint64_t *len_out, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_slice_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_opaque_seq_info(const MirType *ty, int *is_vec_out);
int vir_elem_dtor_not_total(const MirModule *mod, const MirType *ty);
int vir_stride_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_vec_info(const MirType *ty, uint32_t *ew_out, int *esgn_out, int *ebool_out);
int vir_enum_info(const MirModule *mod, const MirType *ty, const MirEnum **en_out);
int vir_res_payload_ok(const MirModule *mod, const MirType *ty, VirArithMode mode);
int vir_res_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode);
int vir_opt_ty_supported(const MirModule *mod, const MirType *ty, VirArithMode mode);
int vir_is_opaque_local_ty(const MirType *ty);
int vir_is_opaque_local_ty_mod(const MirModule *mod, const MirType *ty);
uint32_t vir_struct_leaf_count(const MirModule *mod, const MirStruct *st, int depth);
int vir_struct_leaf_type(const MirModule *mod, const MirStruct *st, uint32_t leaf_idx,
                         const MirType **ty_out, int depth);
int vir_struct_proj_leaf_range(const MirModule *mod, const MirStruct *st,
                               const MirProj *projs, uint32_t proj_count,
                               uint32_t *off_out, uint32_t *cnt_out, const MirType **ty_out);
int vir_resolve_proj_val(Arena *arena, const MirModule *mod,
                         const VirVal *root, const MirPath *path, VirVal *out);
void vir_struct_init_leaf_syms(Arena *arena, const MirModule *mod, const MirStruct *st,
                               const char *prefix, VirVal *v, uint32_t *leaf_cursor,
                               VirArithMode mode, StrArr *decls, int emit_mode);
void vir_struct_bind_leaves(Arena *arena, const MirModule *mod, const MirStruct *st,
                            const char *prefix, const VirVal *v, uint32_t *leaf_cursor,
                            int force_int, DxSubst *subs, uint32_t *sc);
void vir_struct_bind_inv_vars(Arena *arena, const MirModule *mod, const MirStruct *st,
                              const char *prefix, const VirVal *v, uint32_t *leaf_cursor,
                              int force_int, DxVar *vars, uint32_t *vc,
                              DxSubst *subs, uint32_t *sc);
int vir_struct_leaf_inv_ok(const VirVal *v);
void vir_val_alloc_elems(Arena *arena, VirVal *v, uint32_t count);
void vir_val_set_elem(Arena *arena, VirVal *v, uint32_t idx, const char *sym);
const char *vir_val_get_elem(const VirVal *v, uint32_t idx);
void vir_val_set_sub_val(Arena *arena, VirVal *v, uint32_t idx, const VirVal *sub);
const VirVal *vir_val_get_sub_val(const VirVal *v, uint32_t idx);
VirVal vir_val_clone_elems_copy(Arena *arena, const VirVal *v);
const char *vir_utf8_boundary_pred(Arena *arena, const char *bytes, const char *index, const char *length);
int vir_split_top_level_commas(Arena *arena, const char *expr, const char ***parts_out, uint32_t *count_out);
const char *vir_lex_term_pred_w(Arena *arena, VirArithMode mode, uint32_t mw,
                                const char *const *cur_m, const char *const *next_m, uint32_t cnt);
const char *vir_lex_term_pred(Arena *arena, VirArithMode mode,
                              const char *const *cur_m, const char *const *next_m, uint32_t cnt);
const char *vir_slice_endpoint64(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *p);
int vir_resolve_dyn_range(Arena *arena, const VirVal *vals, uint32_t lc, const MirPath *rng_path,
                          const char *base, int is_clamp, int is_vec,
                          const char **lo_out, const char **end_out,
                          const char **bounds_out, const char **has_step_out,
                          const char **step_out, const char **removed_out);
int vir_resolve_slice_sub_bounds_ex(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                    const char *base, const char *utf8_bytes,
                                    const char **lo_out, const char **len_out,
                                    const char **step_out, const char **bounds_out,
                                    int *exact_out, char *err_buf, size_t err_cap);
int vir_resolve_slice_sub_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                 const char *base, const char **lo_out, const char **len_out,
                                 const char **bounds_out, char *err_buf, size_t err_cap);
int vir_resolve_vec_edit_bounds(Arena *arena, const MirInst *in, const VirVal *vals, uint32_t lc,
                                const char *vlen, const char *vcap, const char *added,
                                unsigned kind, unsigned flags,
                                const char **lo_out, const char **hi_out,
                                const char **step_out, const char **has_step_out,
                                const char **new_len_out, const char **bounds_out,
                                const char **fits_cap_out);
const char *vir_bv_coerce(Arena *arena, const VirVal *v, uint32_t dst_w, int dst_bool);
int vir_build_ref_pred(Arena *arena, const MirModule *mod, const char *ref_name,
                              const VirVal *v, VirArithMode mode,
                              const char **pred_out, char *err_buf, size_t err_cap);
int vir_build_struct_inv_pred(Arena *arena, const MirModule *mod, const MirStruct *st,
                                     const VirVal *v, VirArithMode mode,
                                     const char **pred_out, char *err_buf, size_t err_cap);
const char *const *vir_clone_elems(Arena *arena, const VirVal *v);
const char *vir_materialize_scalar_arr(Arena *arena, const VirVal *sv,
                                       uint32_t *seq, uint32_t *aseq,
                                       StrArr *decls, int *uses_arrays);
void vir_havoc_globals(Arena *arena, const MirFunc *fn, VirVal *vals, uint32_t lc,
                       VirArithMode mode, uint32_t *seq, uint32_t *aseq,
                       StrArr *decls, int *uses_arrays);
void vir_compute_func_mir_sha256(Arena *arena, const MirFunc *fn, char out_hex[65]);
const char *vir_const_str(Arena *arena, VirArithMode mode, int64_t val, uint32_t w, int is_signed);
const char *vir_const_str_inst(Arena *arena, VirArithMode mode, const MirInst *in, uint32_t w, int is_signed);
char *vir_dx_to_measure_str_w(Arena *arena, VirArithMode mode, uint32_t mw,
                              const DxNode *n, const DxSubst *subs, uint32_t sc);
char *vir_dx_to_measure_str(Arena *arena, VirArithMode mode,
                                   const DxNode *n, const DxSubst *subs, uint32_t sc);
char *vir_dx_to_str(Arena *arena, const DxNode *n, const DxSubst *subs, uint32_t sc);
int vir_extract_expected_obligations(Arena *arena, const MirModule *mod, const MirFunc *fn,
                                     VirArithMode mode, VirObligation **expected_out,
                                     uint32_t *count_out, char *err_buf, size_t err_cap);
char *vir_fmt(Arena *arena, const char *fmt, ...);
int vir_is_recursive_edge(const MirModule *mod, const MirFunc *caller, const MirFunc *callee);
int vir_func_eff_no_abort(const MirModule *mod, const MirFunc *fn);
int vir_lower_func(Arena *arena, const MirModule *mod, const MirFunc *fn,
                   VirArithMode mode, VirFunc *out_vf, char *err_buf, size_t err_cap);
const char *vir_ob_kind_name(VirObKind k);
int vir_op_is_math_int_ok(MirOpcode op, MirSubOp sub);
int vir_proj_idx64(Arena *arena, const MirSymExpr *ix, uint32_t lc,
                          const VirVal *vals, const char **out_idx64);
int vir_scalar_info(const MirType *ty, uint32_t *width_out, int *signed_out, int *is_bool_out);
int vir_scalar_info_ex(const MirType *ty, uint32_t *width_out, int *signed_out,
                              int *is_bool_out, int *is_float_out);
const char *vir_sort_str(Arena *arena, VirArithMode mode, uint32_t w, int is_bool);
int vir_static_call_depth(const MirModule *mod, const MirFunc *fn,
                                 const MirFunc **stack, uint32_t depth,
                                 unsigned long long *max_out);
int vir_struct_all_fields_valid(const VirVal *v);
int vir_struct_has_inv(const MirStruct *st);
int vir_struct_info(const MirModule *mod, const MirType *ty, const MirStruct **st_out);
int vir_func_requires_is_runtime_evaluable(Arena *arena, const MirModule *mod, const MirFunc *fn);
void virobvec_push(VirObVec *v, VirObligation ob);
