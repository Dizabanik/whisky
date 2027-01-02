#include "vir_internal.h"
#include <ctype.h>
#include <errno.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static int vir_is_valid_hex64(const char *s) {
    if (!s || strlen(s) != 64) return 0;
    for (int i = 0; i < 64; ++i) {
        if (!isxdigit((unsigned char)s[i])) return 0;
    }
    return 1;
}

static int vir_mkdir_p(const char *path) {
    if (!path || !*path) return 0;
    char tmp[1024];
    int n = snprintf(tmp, sizeof(tmp), "%s", path);
    if (n <= 0 || (size_t)n >= sizeof(tmp)) return 0;
    for (char *p = tmp + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
            *p = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return 0;
    return 1;
}

static void vir_strvec_push_unique(StrArr *v, const char *s) {
    if (!s || !*s) return;
    for (uint32_t i = 0; i < v->count; ++i)
        if (!strcmp(v->items[i], s)) return;
    strarr_push(v, s);
}

static int vir_cmp_cstr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa ? sa : "", sb ? sb : "");
}

static void vir_collect_structs_from_type(const MirModule *mod, const MirType *t,
                                          StrArr *structs, int depth) {
    if (!mod || !t || depth > 16) return;
    if (t->kind == MIR_TY_STRUCT && t->name) {
        vir_strvec_push_unique(structs, t->name);
        const MirStruct *st = mir_find_struct(mod, t->name);
        if (st) {
            for (uint32_t fi = 0; fi < st->field_count; ++fi)
                vir_collect_structs_from_type(mod, st->fields[fi].type, structs, depth + 1);
        }
        return;
    }
    if (t->inner) vir_collect_structs_from_type(mod, t->inner, structs, depth + 1);
    if (t->error) vir_collect_structs_from_type(mod, t->error, structs, depth + 1);
}

static void vir_collect_spec_refs(const MirModule *mod, const char *expr, StrArr *specs) {
    if (!mod || !expr || !*expr) return;
    for (const MirFunc *sf = mod->funcs; sf; sf = sf->next) {
        if ((!sf->assurance.is_spec_fn && !sf->assurance.is_math_fn && !sf->assurance.is_proof_fn) ||
            !sf->name || !sf->name[0])
            continue;
        size_t nl = strlen(sf->name);
        const char *p = expr;
        while ((p = strstr(p, sf->name)) != NULL) {
            int ok_l = (p == expr || !(isalnum((unsigned char)p[-1]) || p[-1] == '_'));
            int ok_r = !(isalnum((unsigned char)p[nl]) || p[nl] == '_');
            if (ok_l && ok_r) {
                vir_strvec_push_unique(specs, sf->name);
                break;
            }
            p += nl;
        }
    }
}

void vir_compute_vc_cache_key(Arena *arena,
                              const MirModule *mod,
                              const MirFunc *fn,
                              VirArithMode mode,
                              VirSolverBackend backend,
                              char out_hex[65]) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) {
        memset(out_hex, '0', 64);
        out_hex[64] = '\0';
        return;
    }
    fprintf(f, "wky_vir_vc_v1\nver=%u\ncpc_sig=%s\ncpc_tree=%s\nmode=%s\nbackend=%s\n",
            WKY_MIR_CHECKER_VERSION,
            WKY_CPC_SIG_SHA256,
            WKY_CPC_TREE_SHA256,
            mode == VIR_ARITH_MATH_INT ? "math_int" : "bv",
            backend == VIR_BACKEND_Z3 ? "z3" : "cpc");
    fprintf(f, "strict=%d\nrelease=%d\ndraft=%d\neff_no_abort=%d\n",
            mod->strict_cert ? 1 : 0,
            mod->release_mode ? 1 : 0,
            (mod->draft_mode || fn->assurance.is_draft) ? 1 : 0,
            vir_func_eff_no_abort(mod, fn));
    fputs("---FUNC---\n", f);
    fputs(mir_print_func(arena, fn), f);

    StrArr callees = {0}, specs = {0}, structs = {0};
    for (uint32_t pi = 0; pi < fn->param_count; ++pi)
        vir_collect_structs_from_type(mod, fn->params[pi].type, &structs, 0);
    vir_collect_structs_from_type(mod, fn->ret_type, &structs, 0);
    for (uint32_t li = 0; li < fn->local_count; ++li)
        vir_collect_structs_from_type(mod, fn->locals[li].type, &structs, 0);
    for (uint32_t bi = 0; bi < fn->block_count; ++bi) {
        const MirBlock *blk = &fn->blocks[bi];
        for (uint32_t ii = 0; ii < blk->inst_count; ++ii) {
            if (blk->insts[ii].op == MIR_OP_CALL && blk->insts[ii].callee_name)
                vir_strvec_push_unique(&callees, blk->insts[ii].callee_name);
        }
        vir_collect_spec_refs(mod, blk->loop_invariant_expr, &specs);
        vir_collect_spec_refs(mod, blk->loop_decreases_expr, &specs);
    }
    vir_collect_spec_refs(mod, fn->requires_expr, &specs);
    vir_collect_spec_refs(mod, fn->ensures_expr, &specs);
    vir_collect_spec_refs(mod, fn->ensures_ok_expr, &specs);
    vir_collect_spec_refs(mod, fn->ensures_err_expr, &specs);
    vir_collect_spec_refs(mod, fn->decreases_expr, &specs);

    if (callees.count > 1) qsort(callees.items, callees.count, sizeof(callees.items[0]), vir_cmp_cstr);
    fputs("---CALLEES---\n", f);
    for (uint32_t i = 0; i < callees.count; ++i) {
        const MirFunc *cf = mir_find_func(mod, callees.items[i]);
        if (cf) {
            fputs(mir_print_func_sig(arena, cf), f);
            if (cf->proof_digest[0]) fprintf(f, "digest=%s\n", cf->proof_digest);
            for (uint32_t pi = 0; pi < cf->param_count; ++pi)
                vir_collect_structs_from_type(mod, cf->params[pi].type, &structs, 0);
            vir_collect_structs_from_type(mod, cf->ret_type, &structs, 0);
            vir_collect_spec_refs(mod, cf->requires_expr, &specs);
            vir_collect_spec_refs(mod, cf->ensures_expr, &specs);
            vir_collect_spec_refs(mod, cf->ensures_ok_expr, &specs);
            vir_collect_spec_refs(mod, cf->ensures_err_expr, &specs);
        } else {
            fprintf(f, "extern_missing %s\n", callees.items[i]);
        }
    }

    for (uint32_t i = 0; i < structs.count; ++i) {
        const MirStruct *st = mir_find_struct(mod, structs.items[i]);
        if (st && st->inv_expr) vir_collect_spec_refs(mod, st->inv_expr, &specs);
    }
    for (uint32_t i = 0; i < specs.count; ++i) {
        const MirFunc *sf = mir_find_func(mod, specs.items[i]);
        if (!sf) continue;
        for (uint32_t bi = 0; bi < sf->block_count; ++bi) {
            for (uint32_t ii = 0; ii < sf->blocks[bi].inst_count; ++ii) {
                const MirInst *in = &sf->blocks[bi].insts[ii];
                if (in->op == MIR_OP_CALL && in->callee_name) {
                    const MirFunc *sub = mir_find_func(mod, in->callee_name);
                    if (sub && (sub->assurance.is_spec_fn || sub->assurance.is_math_fn || sub->assurance.is_proof_fn))
                        vir_strvec_push_unique(&specs, sub->name);
                }
            }
        }
    }
    if (specs.count > 1) qsort(specs.items, specs.count, sizeof(specs.items[0]), vir_cmp_cstr);
    fputs("---SPECS---\n", f);
    for (uint32_t i = 0; i < specs.count; ++i) {
        const MirFunc *sf = mir_find_func(mod, specs.items[i]);
        if (sf) fputs(mir_print_func(arena, sf), f);
    }
    if (structs.count > 1) qsort(structs.items, structs.count, sizeof(structs.items[0]), vir_cmp_cstr);
    fputs("---STRUCTS---\n", f);
    for (uint32_t i = 0; i < structs.count; ++i) {
        const MirStruct *st = mir_find_struct(mod, structs.items[i]);
        if (st) fputs(mir_print_struct(arena, st), f);
    }
    fputs("---GLOBALS---\n", f);
    for (const MirGlobal *g = mod->globals; g; g = g->next) {
        fprintf(f, "g %s const=%d pub=%d ty=%d ik=%d ii=%lld ih=%llu hih=%d\n",
                g->name ? g->name : "", g->is_const ? 1 : 0, g->is_pub ? 1 : 0,
                g->type ? (int)g->type->kind : -1, g->init_kind,
                (long long)g->init_int, (unsigned long long)g->init_int_hi, g->has_init_int_hi);
        if (g->init_kind == 2) fprintf(f, "gf %.17g\n", g->init_float);
        else if (g->init_kind == 3 && g->init_str) {
            fprintf(f, "gs %zu:", g->init_str_len);
            fwrite(g->init_str, 1, g->init_str_len, f);
            fputc('\n', f);
        }
    }
    fputs("---ENUMS---\n", f);
    for (const MirEnum *e = mod->enums; e; e = e->next) {
        fprintf(f, "e %s vc=%u", e->name ? e->name : "", e->variant_count);
        for (uint32_t vi = 0; vi < e->variant_count; ++vi)
            fprintf(f, " %s:%u", e->variants[vi].name ? e->variants[vi].name : "", e->variants[vi].payload_count);
        fputc('\n', f);
    }
    fputs("---REFINEMENTS---\n", f);
    for (const MirRefinement *rf = mod->refinements; rf; rf = rf->next) {
        fprintf(f, "r %s base=%d %s\n",
                rf->name ? rf->name : "",
                rf->base_type ? (int)rf->base_type->kind : -1,
                rf->pred_expr ? rf->pred_expr : "");
    }
    free(callees.items);
    free(specs.items);
    free(structs.items);
    fclose(f);
    still_sha256_hex((const unsigned char *)buf, sz, out_hex);
    free(buf);
}

/* Returns: 1 = verified hit, 0 = miss, -1 = tampered/corrupt (fail-closed). */
static int vir_vc_cache_try_load(const char *cache_dir, const char key_hex[65],
                                 const char *func_name, VirArithMode mode,
                                 VirSolverBackend backend,
                                 uint32_t *ob_count_out, int *depth_proved_out,
                                 char proof_digest_out[65],
                                 char *err_buf, size_t err_cap) {
    char path[1200];
    snprintf(path, sizeof(path), "%s/%s.wvc_vir", cache_dir, key_hex);
    struct stat lst;
    if (lstat(path, &lst) != 0) return 0;
    if (!S_ISREG(lst.st_mode)) {
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (non-regular file/symlink '%s')", path);
        return -1;
    }
    if (lst.st_size <= 0 || lst.st_size > 256 * 1024) {
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (invalid size in '%s')", path);
        return -1;
    }
    FILE *f = fopen(path, "rb");
    if (!f) return 0;
    char *raw = malloc((size_t)lst.st_size + 1);
    if (!raw) { fclose(f); return 0; }
    size_t got = fread(raw, 1, (size_t)lst.st_size, f);
    fclose(f);
    raw[got] = '\0';

    char *mac_line = strstr(raw, "\nmac=");
    if (!mac_line) {
        free(raw);
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (missing MAC in '%s')", path);
        return -1;
    }
    size_t plen = (size_t)(mac_line - raw) + 1;
    char file_mac[128] = "";
    const char *mp = mac_line + 5;
    size_t mi = 0;
    while (mp[mi] && mp[mi] != '\n' && mp[mi] != '\r' && mi + 1 < sizeof(file_mac)) {
        file_mac[mi] = mp[mi];
        mi++;
    }
    file_mac[mi] = '\0';
    if (!vir_is_valid_hex64(file_mac)) {
        free(raw);
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (malformed MAC in '%s')", path);
        return -1;
    }
    char *auth = malloc(plen + 64);
    if (!auth) { free(raw); return 0; }
    memcpy(auth, raw, plen);
    memcpy(auth + plen, key_hex, 64);
    char exp_mac[65];
    still_sha256_hex((const unsigned char *)auth, plen + 64, exp_mac);
    free(auth);
    if (strcmp(exp_mac, file_mac) != 0) {
        free(raw);
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (MAC mismatch in '%s')", path);
        return -1;
    }

    raw[plen] = '\0';
    int saw_hdr = 0, saw_key = 0, saw_ver = 0, saw_mode = 0, saw_be = 0, saw_fn = 0;
    int saw_obs = 0, saw_dp = 0, saw_pd = 0;
    uint32_t ob_cnt = 0;
    int dp = 0;
    char pd[65] = "";
    const char *exp_mode = (mode == VIR_ARITH_MATH_INT) ? "math_int" : "bv";
    const char *exp_be = (backend == VIR_BACKEND_Z3) ? "z3" : "cpc";
    for (char *ln = raw; *ln; ) {
        char *nl = strchr(ln, '\n');
        if (nl) *nl = '\0';
        if (!strcmp(ln, "wky_vir_vc_v1")) saw_hdr = 1;
        else if (!strncmp(ln, "key=", 4)) {
            if (strcmp(ln + 4, key_hex) != 0) goto bad;
            saw_key = 1;
        } else if (!strncmp(ln, "ver=", 4)) {
            if ((unsigned)strtoul(ln + 4, NULL, 10) != WKY_MIR_CHECKER_VERSION) goto bad;
            saw_ver = 1;
        } else if (!strncmp(ln, "mode=", 5)) {
            if (strcmp(ln + 5, exp_mode) != 0) goto bad;
            saw_mode = 1;
        } else if (!strncmp(ln, "backend=", 8)) {
            if (strcmp(ln + 8, exp_be) != 0) goto bad;
            saw_be = 1;
        } else if (!strncmp(ln, "func=", 5)) {
            if (strcmp(ln + 5, func_name) != 0) goto bad;
            saw_fn = 1;
        } else if (!strncmp(ln, "obs=", 4)) {
            ob_cnt = (uint32_t)strtoul(ln + 4, NULL, 10);
            saw_obs = 1;
        } else if (!strncmp(ln, "depth_proved=", 13)) {
            dp = (strcmp(ln + 13, "1") == 0) ? 1 : 0;
            saw_dp = 1;
        } else if (!strncmp(ln, "proof=", 6)) {
            if (!vir_is_valid_hex64(ln + 6)) goto bad;
            memcpy(pd, ln + 6, 65);
            saw_pd = 1;
        }
        if (!nl) break;
        ln = nl + 1;
    }
    free(raw);
    if (!saw_hdr || !saw_key || !saw_ver || !saw_mode || !saw_be || !saw_fn || !saw_obs || !saw_dp || !saw_pd) {
        snprintf(err_buf, err_cap, "vir cache integrity FAILED (incomplete shard '%s')", path);
        return -1;
    }
    if (ob_count_out) *ob_count_out = ob_cnt;
    if (depth_proved_out) *depth_proved_out = dp;
    if (proof_digest_out) memcpy(proof_digest_out, pd, 65);
    return 1;
bad:
    free(raw);
    snprintf(err_buf, err_cap, "vir cache integrity FAILED (field mismatch in '%s')", path);
    return -1;
}

static int vir_vc_cache_save(const char *cache_dir, const char key_hex[65],
                             const char *func_name, VirArithMode mode,
                             VirSolverBackend backend,
                             uint32_t ob_count, int depth_proved,
                             const char proof_digest[65]) {
    if (!vir_mkdir_p(cache_dir)) return 0;
    char payload[1024];
    int n = snprintf(payload, sizeof(payload),
                     "wky_vir_vc_v1\nkey=%s\nver=%u\nmode=%s\nbackend=%s\nfunc=%s\nobs=%u\ndepth_proved=%d\nproof=%s\n",
                     key_hex, WKY_MIR_CHECKER_VERSION,
                     mode == VIR_ARITH_MATH_INT ? "math_int" : "bv",
                     backend == VIR_BACKEND_Z3 ? "z3" : "cpc",
                     func_name, ob_count, depth_proved ? 1 : 0, proof_digest);
    if (n <= 0 || (size_t)n >= sizeof(payload)) return 0;
    char *auth = malloc((size_t)n + 64);
    if (!auth) return 0;
    memcpy(auth, payload, (size_t)n);
    memcpy(auth + n, key_hex, 64);
    char mac[65];
    still_sha256_hex((const unsigned char *)auth, (size_t)n + 64, mac);
    free(auth);

    char tmp_path[1200], dst_path[1200];
    snprintf(dst_path, sizeof(dst_path), "%s/%s.wvc_vir", cache_dir, key_hex);
    snprintf(tmp_path, sizeof(tmp_path), "%s/.tmp_vir_%ld_%s", cache_dir, (long)getpid(), key_hex);
    int fd = -1;
    for (int tries = 0; tries < 8; ++tries) {
        char tmpl[1220];
        snprintf(tmpl, sizeof(tmpl), "%s/.tmp_vir_XXXXXX", cache_dir);
        fd = mkstemp(tmpl);
        if (fd >= 0) {
            snprintf(tmp_path, sizeof(tmp_path), "%s", tmpl);
            break;
        }
    }
    if (fd < 0) return 0;
    FILE *wf = fdopen(fd, "wb");
    if (!wf) { close(fd); unlink(tmp_path); return 0; }
    fprintf(wf, "%smac=%s\n", payload, mac);
    int err = ferror(wf);
    if (fclose(wf) != 0 || err) { unlink(tmp_path); return 0; }
    if (rename(tmp_path, dst_path) != 0) { unlink(tmp_path); return 0; }
    return 1;
}

VirValidateStatus vir_validate_manifest_backend(const VirObligation *expected,
                                                uint32_t expected_count,
                                                const VirObligation *emitted,
                                                uint32_t emitted_count,
                                                const char expected_mir_sha256[65],
                                                int require_discharged,
                                                VirSolverBackend backend,
                                                char *err_buf, size_t err_cap) {
    unsigned char *matched = expected_count ? calloc(expected_count, 1) : NULL;
    for (uint32_t i = 0; i < emitted_count; ++i) {
        if (!emitted[i].oid) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: emitted obligation %u has null oid", i);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        for (uint32_t j = i + 1; j < emitted_count; ++j) {
            if (emitted[j].oid && strcmp(emitted[i].oid, emitted[j].oid) == 0) {
                free(matched);
                snprintf(err_buf, err_cap, "vir manifest: duplicate obligation '%s'", emitted[i].oid);
                return VIR_VAL_DUPLICATE_OB;
            }
        }
    }
    for (uint32_t i = 0; i < emitted_count; ++i) {
        const VirObligation *em = &emitted[i];
        int found = -1;
        for (uint32_t k = 0; k < expected_count; ++k)
            if (strcmp(em->oid, expected[k].oid) == 0) { found = (int)k; break; }
        if (found < 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: unexpected/substituted obligation '%s'", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        const VirObligation *ex = &expected[found];
        matched[found] = 1;
        if ((em->assumption_mask & ~VIR_ASSUME_ALLOWED_MASK) != 0 ||
            (em->assumption_mask & ~ex->assumption_mask) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' uses unapproved assumption mask 0x%x (expected <= 0x%x)",
                     em->oid, em->assumption_mask, ex->assumption_mask);
            return VIR_VAL_UNAPPROVED_ASSUMPTION;
        }
        if (expected_mir_sha256 && expected_mir_sha256[0] &&
            strncmp(em->mir_sha256, expected_mir_sha256, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' has stale MIR digest (proof evidence does not match current MIR)",
                     em->oid);
            return VIR_VAL_STALE_EVIDENCE;
        }
        if (em->kind != ex->kind || em->block_id != ex->block_id || em->inst_idx != ex->inst_idx ||
            em->is_req_def != ex->is_req_def ||
            (ex->decl_limit > 0 && em->decl_limit != ex->decl_limit) ||
            em->op != ex->op || em->sub_op != ex->sub_op || em->bit_width != ex->bit_width ||
            em->is_signed != ex->is_signed ||
            strcmp(em->operands_sig ? em->operands_sig : "", ex->operands_sig ? ex->operands_sig : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' substituted operation/operands metadata", em->oid);
            return VIR_VAL_SUBSTITUTED_OB;
        }
        if (strcmp(em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' path condition mismatch (got '%s', expected '%s')",
                     em->oid, em->path_cond ? em->path_cond : "", ex->path_cond ? ex->path_cond : "");
            return VIR_VAL_PATH_COND_MISMATCH;
        }
        if (strncmp(em->state_digest, ex->state_digest, 64) != 0) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: obligation '%s' entry/current state digest mismatch", em->oid);
            return VIR_VAL_STATE_MISMATCH;
        }
        if (strcmp(em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "") != 0) {
            free(matched);
            snprintf(err_buf, err_cap,
                     "vir manifest: obligation '%s' predicate mismatch (got '%s', expected '%s')",
                     em->oid, em->predicate ? em->predicate : "", ex->predicate ? ex->predicate : "");
            return VIR_VAL_PREDICATE_MISMATCH;
        }
        if (require_discharged) {
            int ok_st = (backend == VIR_BACKEND_CPC_ETHOS)
                ? (em->status == VIR_OB_VERIFIED_CPC_ETHOS)
                : (em->status == VIR_OB_VERIFIED_Z3 || em->status == VIR_OB_VERIFIED_CPC_ETHOS);
            if (!ok_st || !em->proof_digest[0]) {
                free(matched);
                snprintf(err_buf, err_cap, "vir manifest: obligation '%s' is not independently discharged (status=%d)",
                         em->oid, (int)em->status);
                return VIR_VAL_UNRESOLVED_OB;
            }
        }
    }
    for (uint32_t k = 0; k < expected_count; ++k) {
        if (!matched[k]) {
            free(matched);
            snprintf(err_buf, err_cap, "vir manifest: missing required obligation '%s'", expected[k].oid);
            return VIR_VAL_MISSING_OB;
        }
    }
    free(matched);
    return VIR_VAL_OK;
}

VirValidateStatus vir_validate_manifest(const VirObligation *expected,
                                        uint32_t expected_count,
                                        const VirObligation *emitted,
                                        uint32_t emitted_count,
                                        const char expected_mir_sha256[65],
                                        int require_discharged,
                                        char *err_buf, size_t err_cap) {
    return vir_validate_manifest_backend(expected, expected_count, emitted, emitted_count,
                                         expected_mir_sha256, require_discharged,
                                         VIR_BACKEND_CPC_ETHOS, err_buf, err_cap);
}

static int vir_has_bv_int_conv(const char *s) {
    return s && (strstr(s, "ubv_to_int") || strstr(s, "sbv_to_int") ||
                 strstr(s, "int2bv") || strstr(s, "bv2nat"));
}

static int vir_has_quantifier(const char *s) {
    if (!s) return 0;
    static const char *const kws[2] = { "(forall", "(exists" };
    for (int ki = 0; ki < 2; ++ki) {
        size_t kl = 7;
        const char *p = s;
        while ((p = strstr(p, kws[ki])) != NULL) {
            char next = p[kl];
            if (next == ' ' || next == '\t' || next == '\n' || next == '\r' || next == '(')
                return 1;
            p += kl;
        }
    }
    return 0;
}

static const char *vir_select_logic_lim(const VirFunc *vf, uint32_t dlim,
                                        const char *path_cond, const char *extra_pred) {
    uint32_t n = dlim <= vf->decl_count ? dlim : vf->decl_count;
    if (vir_has_bv_int_conv(path_cond) || vir_has_quantifier(path_cond) ||
        vir_has_bv_int_conv(extra_pred) || vir_has_quantifier(extra_pred)) return "ALL";
    for (uint32_t i = 0; i < n; ++i)
        if (vir_has_bv_int_conv(vf->decls[i]) || vir_has_quantifier(vf->decls[i])) return "ALL";
    if (vf->mode != VIR_ARITH_MATH_INT)
        return vf->uses_arrays ? "QF_ABV" : "QF_BV";
    if (vf->uses_arrays) return "ALL";
    if ((path_cond && (strstr(path_cond, "(* ") || strstr(path_cond, "(div ") || strstr(path_cond, "(mod "))) ||
        (extra_pred && (strstr(extra_pred, "(* ") || strstr(extra_pred, "(div ") || strstr(extra_pred, "(mod "))))
        return "QF_NIA";
    for (uint32_t i = 0; i < n; ++i) {
        const char *d = vf->decls[i];
        if (d && (strstr(d, "(* ") || strstr(d, "(div ") || strstr(d, "(mod ")))
            return "QF_NIA";
    }
    return "QF_LIA";
}

static const char *vir_select_logic(const VirFunc *vf, const char *extra_pred) {
    return vir_select_logic_lim(vf, vf->decl_count, NULL, extra_pred);
}

static uint32_t vir_ob_dlim(const VirFunc *vf, const VirObligation *ob) {
    uint32_t dlim = (ob->decl_limit > 0 && ob->decl_limit <= vf->decl_count) ? ob->decl_limit : vf->decl_count;
    if (ob->is_req_def && vf->req_decl_count > 0)
        dlim = vf->req_decl_count - 1u;
    return dlim;
}

char *vir_emit_smt2_obligation(Arena *arena, const VirFunc *vf, const VirObligation *ob) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return arena_strdup(arena, "");
    uint32_t dlim = vir_ob_dlim(vf, ob);
    fprintf(f, "(set-logic %s)\n", vir_select_logic_lim(vf, dlim, ob->path_cond, ob->predicate));
    for (uint32_t i = 0; i < dlim; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n", ob->path_cond, ob->predicate);
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

static char *vir_emit_smt2_z3_batch(Arena *arena, const VirFunc *vf) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return NULL;
    const char *logic = vir_select_logic(vf, NULL);
    for (uint32_t i = 0; i < vf->ob_count; ++i) {
        if (vir_has_bv_int_conv(vf->obs[i].path_cond) || vir_has_quantifier(vf->obs[i].path_cond) ||
            vir_has_bv_int_conv(vf->obs[i].predicate) || vir_has_quantifier(vf->obs[i].predicate)) {
            logic = "ALL";
            break;
        }
    }
    fprintf(f, "(set-logic %s)\n", logic);
    for (uint32_t i = 0; i < vf->decl_count; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    if (vf->ob_count == 1) {
        fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n",
                vf->obs[0].path_cond, vf->obs[0].predicate);
    } else {
        fputs("(assert (or", f);
        for (uint32_t i = 0; i < vf->ob_count; ++i)
            fprintf(f, " (and %s (not %s))", vf->obs[i].path_cond, vf->obs[i].predicate);
        fputs("))\n(check-sat)\n", f);
    }
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

static char *vir_emit_smt2_obligation_model(Arena *arena, const VirFunc *vf, const VirObligation *ob) {
    char *buf = NULL;
    size_t sz = 0;
    FILE *f = open_memstream(&buf, &sz);
    if (!f) return NULL;
    uint32_t dlim = vir_ob_dlim(vf, ob);
    fprintf(f, "(set-logic %s)\n", vir_select_logic_lim(vf, dlim, ob->path_cond, ob->predicate));
    for (uint32_t i = 0; i < dlim; ++i)
        fprintf(f, "%s\n", vf->decls[i]);
    fprintf(f, "(assert (and %s (not %s)))\n(check-sat)\n(get-model)\n",
            ob->path_cond, ob->predicate);
    fclose(f);
    char *out = arena_strdup(arena, buf);
    free(buf);
    return out;
}

static double vir_elapsed_ms(struct timespec t0, struct timespec t1) {
    return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
           (double)(t1.tv_nsec - t0.tv_nsec) / 1000000.0;
}

int vir_verify_func_ex(Arena *arena,
                       const MirModule *mod,
                       const MirFunc *fn,
                       VirArithMode mode,
                       VirSolverBackend backend,
                       const char *cpc_sig_path,
                       const VirCacheOpts *cache_opts,
                       VirCacheStats *cache_stats,
                       VirReplayFn replay_fn,
                       VirFunc *out_vf,
                       char *err_buf, size_t err_cap) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    if (backend == VIR_BACKEND_Z3 && (mod->strict_cert || mod->release_mode)) {
        snprintf(err_buf, err_cap,
                 "vir: --vir-backend=z3 is forbidden under --strict-cert/--release (requires CPC + Ethos)");
        return 0;
    }

    int use_cache = (backend == VIR_BACKEND_Z3 &&
                     !mod->strict_cert && !mod->release_mode &&
                     (cache_opts ? cache_opts->enable_cache : 1));
    const char *env_nc = getenv("WKY_NO_VC_CACHE");
    if (env_nc && env_nc[0] == '1') use_cache = 0;
    const char *cache_dir = (cache_opts && cache_opts->cache_dir && cache_opts->cache_dir[0])
                                ? cache_opts->cache_dir : ".wky-cache/vir";

    char vkey[65] = "";
    if (use_cache) {
        vir_compute_vc_cache_key(arena, mod, fn, mode, backend, vkey);
        uint32_t cached_obs = 0;
        int cached_dp = 0;
        char cached_pd[65] = "";
        int cr = vir_vc_cache_try_load(cache_dir, vkey, fn->name, mode, backend,
                                       &cached_obs, &cached_dp, cached_pd,
                                       err_buf, err_cap);
        if (cr == -1) {
            if (cache_stats) cache_stats->cache_tampered++;
            return 0;
        }
        if (cr == 1) {
            if (out_vf) {
                memset(out_vf, 0, sizeof(*out_vf));
                out_vf->name = arena_strdup(arena, fn->name);
                out_vf->mode = mode;
                out_vf->ob_count = cached_obs;
                out_vf->depth_bound_proved = cached_dp;
            }
            if (cache_stats) {
                cache_stats->funcs_checked++;
                cache_stats->cache_hits++;
                cache_stats->obligations_checked += cached_obs;
                clock_gettime(CLOCK_MONOTONIC, &t1);
                cache_stats->elapsed_ms += vir_elapsed_ms(t0, t1);
            }
            return 1;
        }
        if (cache_stats) cache_stats->cache_misses++;
    }

    VirFunc vf = {0};
    if (!vir_lower_func(arena, mod, fn, mode, &vf, err_buf, err_cap)) return 0;

    VirObligation *expected = NULL;
    uint32_t expected_cnt = 0;
    if (!vir_extract_expected_obligations(arena, mod, fn, mode, &expected, &expected_cnt, err_buf, err_cap))
        return 0;

    VirValidateStatus vs = vir_validate_manifest_backend(expected, expected_cnt, vf.obs, vf.ob_count,
                                                         vf.mir_sha256, 0, backend, err_buf, err_cap);
    if (vs != VIR_VAL_OK) return 0;

    /* Contradictory entry assumptions check: prove @requires / @refinement / struct @inv is NOT unsat! */
    if (vf.has_entry_assumptions) {
        char *buf = NULL; size_t sz = 0;
        FILE *sf = open_memstream(&buf, &sz);
        if (sf) {
            fprintf(sf, "(set-logic %s)\n", vir_select_logic(&vf, NULL));
            for (uint32_t i = 0; i < vf.req_decl_count; ++i)
                fprintf(sf, "%s\n", vf.decls[i]);
            fputs("(check-sat)\n", sf);
            fclose(sf);
            if (backend == VIR_BACKEND_Z3) {
                char zerr[512] = "";
                WkyZ3Status zs = wky_z3_check_smt(buf, NULL, 0, zerr, sizeof(zerr));
                free(buf);
                if (zs == WKY_Z3_UNSAT) {
                    snprintf(err_buf, err_cap,
                             "vir: [contradictory_assumptions] '%s' has contradictory/unsatisfiable entry assumptions",
                             fn->name);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
                if (zs != WKY_Z3_SAT) {
                    snprintf(err_buf, err_cap,
                             "vir: [solver_limit] '%s' could not verify entry assumptions satisfiability (fail-closed): %s",
                             fn->name, zerr);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
            } else {
                WkyAletheReport srep = {0};
                char serr[512] = "";
                WkyAletheStatus sst = wky_cvc5_cpc_prove_and_check(arena, buf, cpc_sig_path, 1, &srep, serr, sizeof(serr));
                free(buf);
                if (sst == WKY_ALETHE_OK) {
                    snprintf(err_buf, err_cap,
                             "vir: [contradictory_assumptions] '%s' has contradictory/unsatisfiable entry assumptions (@requires/@refinement/@inv certified unsat)",
                             fn->name);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
                if (sst != WKY_ALETHE_SAT) {
                    const char *cat = (strstr(serr, "timed out") || strstr(serr, "timeout") || strstr(serr, "unknown"))
                                          ? "solver_limit" : "invalid_certificate";
                    snprintf(err_buf, err_cap,
                             "vir: [%s] '%s' could not verify entry assumptions satisfiability (fail-closed): %s",
                             cat, fn->name, serr);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
            }
        }
    }

    char combined_digest[65];
    memset(combined_digest, '0', 64);
    combined_digest[64] = '\0';

    if (backend == VIR_BACKEND_Z3) {
        int has_interleaved = 0;
        for (uint32_t i = 0; i < vf.ob_count; ++i) {
            uint32_t dl = vir_ob_dlim(&vf, &vf.obs[i]);
            if (vf.obs[i].is_req_def || dl < vf.decl_count) {
                for (uint32_t j = dl; j < vf.decl_count; ++j) {
                    if (vf.decls[j] && strstr(vf.decls[j], "(assert ") != NULL) {
                        has_interleaved = 1;
                        break;
                    }
                }
            }
            if (has_interleaved) break;
        }
        int fast_all_ok = 0;
        if (vf.ob_count == 0) {
            still_sha256_hex((const unsigned char *)"vir_z3_trivial_ok", 17, combined_digest);
            fast_all_ok = 1;
        } else if (!has_interleaved) {
            char *bsmt = vir_emit_smt2_z3_batch(arena, &vf);
            char zerr[512] = "";
            if (bsmt) {
                still_sha256_hex((const unsigned char *)bsmt, strlen(bsmt), combined_digest);
                WkyZ3Status zs = wky_z3_check_smt(bsmt, NULL, 0, zerr, sizeof(zerr));
                if (zs == WKY_Z3_UNSAT) {
                    for (uint32_t i = 0; i < vf.ob_count; ++i) {
                        vf.obs[i].status = VIR_OB_VERIFIED_Z3;
                        memcpy(vf.obs[i].proof_digest, combined_digest, 65);
                    }
                    fast_all_ok = 1;
                } else if (zs == WKY_Z3_ERROR) {
                    snprintf(err_buf, err_cap, "vir: [solver_limit] Z3 error in '%s': %s", fn->name, zerr);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
            }
        }
        if (!fast_all_ok) {
            char *dig_acc = NULL; size_t dsz = 0;
            FILE *df = open_memstream(&dig_acc, &dsz);
            for (uint32_t i = 0; i < vf.ob_count; ++i) {
                VirObligation *ob = &vf.obs[i];
                char *msmt = vir_emit_smt2_obligation_model(arena, &vf, ob);
                char ce[1024] = "", zerr[512] = "";
                WkyZ3Status zs = msmt ? wky_z3_check_smt(msmt, ce, sizeof(ce), zerr, sizeof(zerr)) : WKY_Z3_ERROR;
                if (zs == WKY_Z3_UNSAT) {
                    ob->status = VIR_OB_VERIFIED_Z3;
                    still_sha256_hex((const unsigned char *)msmt, strlen(msmt), ob->proof_digest);
                    if (df) fprintf(df, "%s\n", ob->proof_digest);
                } else if (zs == WKY_Z3_SAT) {
                    if (df) fclose(df);
                    free(dig_acc);
                    ob->status = VIR_OB_REFUTED;
                    char replay[512] = "";
                    const char *ctx_p = ((ob->kind == VIR_OB_REQUIRES ||
                                          ob->kind == VIR_OB_CAST_RANGE ||
                                          (ob->kind == VIR_OB_BOUNDS && ob->operands_sig && strncmp(ob->operands_sig, "vec_", 4) == 0)) &&
                                         ob->operands_sig && ob->operands_sig[0]) ? " [" : "";
                    const char *ctx = ctx_p[0] ? ob->operands_sig : "";
                    const char *ctx_s = ctx_p[0] ? "]" : "";
                    if (replay_fn && ce[0] && replay_fn(mod, fn->name, ce, replay, sizeof(replay)) > 0) {
                        snprintf(err_buf, err_cap,
                                 "vir: [false_claim] obligation '%s' refuted%s%s%s (%s): %s",
                                 ob->oid, ctx_p, ctx, ctx_s, replay, ob->predicate);
                    } else if (ce[0]) {
                        snprintf(err_buf, err_cap,
                                 "vir: [false_claim] obligation '%s' refuted%s%s%s (abstract model: %.280s): %s",
                                 ob->oid, ctx_p, ctx, ctx_s, ce, ob->predicate);
                    } else {
                        snprintf(err_buf, err_cap,
                                 "vir: [false_claim] obligation '%s' refuted%s%s%s: %s",
                                 ob->oid, ctx_p, ctx, ctx_s, ob->predicate);
                    }
                    if (out_vf) *out_vf = vf;
                    return 0;
                } else {
                    if (df) fclose(df);
                    free(dig_acc);
                    ob->status = strstr(zerr, "timeout") ? VIR_OB_TIMEOUT_UNRESOLVED : VIR_OB_UNKNOWN_UNRESOLVED;
                    snprintf(err_buf, err_cap, "vir: [solver_limit] obligation '%s' unresolved (Z3): %s",
                             ob->oid, zerr);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
            }
            if (df) fclose(df);
            if (dig_acc) {
                still_sha256_hex((const unsigned char *)dig_acc, dsz, combined_digest);
                free(dig_acc);
            }
        }
    } else {
        WkyCpcBatchItem *batch = vf.ob_count ? calloc(vf.ob_count, sizeof(*batch)) : NULL;
        char **smts = vf.ob_count ? calloc(vf.ob_count, sizeof(*smts)) : NULL;
        for (uint32_t i = 0; i < vf.ob_count; ++i) {
            smts[i] = vir_emit_smt2_obligation(arena, &vf, &vf.obs[i]);
            batch[i].smt_source = smts[i];
        }
        wky_cvc5_cpc_prove_batch(batch, vf.ob_count, cpc_sig_path, 1);
        for (uint32_t i = 0; i < vf.ob_count; ++i) {
            VirObligation *ob = &vf.obs[i];
            WkyAletheStatus st = batch[i].status;
            if (st == WKY_ALETHE_OK) {
                if (!batch[i].report.proof_sha256[0]) {
                    ob->status = VIR_OB_UNKNOWN_UNRESOLVED;
                    snprintf(err_buf, err_cap,
                             "vir: [invalid_certificate] obligation '%s' missing verified CPC proof digest",
                             ob->oid);
                    free(batch); free(smts);
                    if (out_vf) *out_vf = vf;
                    return 0;
                }
                ob->status = VIR_OB_VERIFIED_CPC_ETHOS;
                memcpy(ob->proof_digest, batch[i].report.proof_sha256, 65);
            } else if (st == WKY_ALETHE_SAT) {
                ob->status = VIR_OB_REFUTED;
                const char *ctx_p = ((ob->kind == VIR_OB_REQUIRES ||
                                      ob->kind == VIR_OB_CAST_RANGE ||
                                      (ob->kind == VIR_OB_BOUNDS && ob->operands_sig && strncmp(ob->operands_sig, "vec_", 4) == 0)) &&
                                     ob->operands_sig && ob->operands_sig[0]) ? " [" : "";
                const char *ctx = ctx_p[0] ? ob->operands_sig : "";
                const char *ctx_s = ctx_p[0] ? "]" : "";
                snprintf(err_buf, err_cap, "vir: [false_claim] obligation '%s' refuted%s%s%s (abstract sat model): %s",
                         ob->oid, ctx_p, ctx, ctx_s, ob->predicate);
                free(batch); free(smts);
                if (out_vf) *out_vf = vf;
                return 0;
            } else if (strstr(batch[i].err, "timed out") || strstr(batch[i].err, "timeout")) {
                ob->status = VIR_OB_TIMEOUT_UNRESOLVED;
                snprintf(err_buf, err_cap, "vir: [solver_limit] obligation '%s' unresolved (timeout): %s",
                         ob->oid, batch[i].err);
                free(batch); free(smts);
                if (out_vf) *out_vf = vf;
                return 0;
            } else {
                ob->status = VIR_OB_UNKNOWN_UNRESOLVED;
                snprintf(err_buf, err_cap, "vir: [invalid_certificate] obligation '%s' unresolved: %s",
                         ob->oid, batch[i].err);
                free(batch); free(smts);
                if (out_vf) *out_vf = vf;
                return 0;
            }
        }
        free(batch);
        free(smts);
    }

    vs = vir_validate_manifest_backend(expected, expected_cnt, vf.obs, vf.ob_count,
                                       vf.mir_sha256, 1, backend, err_buf, err_cap);
    if (vs == VIR_VAL_OK && fn->assurance.max_depth > 0)
        vf.depth_bound_proved = 1;
    if (vs == VIR_VAL_OK && use_cache && vkey[0]) {
        if (vir_vc_cache_save(cache_dir, vkey, fn->name, mode, backend,
                              vf.ob_count, vf.depth_bound_proved, combined_digest) &&
            cache_stats) {
            cache_stats->cache_writes++;
        }
    }
    if (cache_stats) {
        cache_stats->funcs_checked++;
        cache_stats->obligations_checked += vf.ob_count;
        clock_gettime(CLOCK_MONOTONIC, &t1);
        cache_stats->elapsed_ms += vir_elapsed_ms(t0, t1);
    }
    if (out_vf) *out_vf = vf;
    return vs == VIR_VAL_OK;
}

int vir_verify_func_strict(Arena *arena, const MirModule *mod, const MirFunc *fn,
                           VirArithMode mode, const char *cpc_sig_path,
                           VirFunc *out_vf, char *err_buf, size_t err_cap) {
    return vir_verify_func_ex(arena, mod, fn, mode, VIR_BACKEND_CPC_ETHOS,
                              cpc_sig_path, NULL, NULL, NULL, out_vf, err_buf, err_cap);
}
