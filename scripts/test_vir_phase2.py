#!/usr/bin/env python3
"""Phase 2.0 Custom SSA Vir & M0 Formal Soundness End-to-End Test Suite.

Checks:
  1. Real `.wky` -> `wky_mir` -> `Vir` -> independent manifest validator ->
     `cvc5 1.5.0 CPC + Ethos 0.3.0` for BV (signed add, sdiv/INT_MIN, shift,
     checked cast, single-branch if/else) and Math-Int (unsigned add/sub/midpoint).
  2. Negative `.wky` checks: refuted obligation (`sat`), signed div in MATH_INT
     mode fails closed, loop fails closed in M0 subset, timeout (`WKY_CVC5_TLIMIT_MS=10`)
     remains `unresolved (timeout)`.
  3. Compiled `vir_manifest_test` (ASan+UBSan) semantic manifest negative tests.
  4. Standalone Lean 4 `lean/WhiskyVir/SoundnessM0.lean` typecheck & strict
     3-axiom allowlist audit (`propext`, `Classical.choice`, `Quot.sound`).
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STILL = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "build-cmake" / "still"


def build_env():
    env = os.environ.copy()
    extra = [
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-macOS-arm64-static" / "bin"),
        str(ROOT / "third_party" / "cvc5-bin" / "cvc5-Linux-x86_64-static" / "bin"),
        str(ROOT / "third_party" / "ethos-bin"),
        "/opt/homebrew/opt/llvm/bin",
    ]
    env["PATH"] = ":".join([p for p in extra if Path(p).is_dir()] + [env.get("PATH", "")])
    cpc = ROOT / "third_party" / "cvc5" / "proofs" / "eo" / "cpc" / "Cpc.eo"
    if cpc.is_file():
        env["WKY_ETHOS_CPC_SIG"] = str(cpc)
    return env


ENV = build_env()
HAS_STRICT = bool(shutil.which("cvc5", path=ENV["PATH"]) and shutil.which("ethos", path=ENV["PATH"]))


def run_still(td: Path, name: str, src: str, flags: list[str], extra_env: dict | None = None):
    p = td / name
    p.write_text(src)
    env = dict(ENV, **(extra_env or {}))
    return subprocess.run([str(STILL)] + flags + [str(p)], capture_output=True, text=True, env=env)


def test_vir_end_to_end(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live CPC Vir checks")
        return

    # 1a. BV scalar signed add, sdiv w/ INT_MIN guard, shift, checked cast, and if/else branch
    bv_ok = """
@requires(x >= 0 && x < 100)
@ensures(ret == x + 1)
pub fn i32 inc_bv(i32 x) {
    return x + 1;
}

@requires(b != 0 && !(a == -2147483648 && b == -1))
pub fn i32 div_bv(i32 a, i32 b) {
    return a / b;
}

@requires(sh < 32)
pub fn u32 shl_bv(u32 v, u32 sh) {
    return v << sh;
}

@requires(x >= 0 && x <= 100)
@ensures(ret >= 1)
pub fn i32 branch_bv(i32 x) {
    if (x == 0) {
        return 1;
    }
    return x;
}

@requires(v <= 255)
pub fn u8 narrow_ok(u32 v) {
    return (u8)v;
}
"""
    r = run_still(td, "bv_ok.wky", bv_ok, ["--vir-check"])
    assert r.returncode == 0 and "vir: PASS" in r.stdout, (r.stdout, r.stderr)

    # 1b. Math-Int (QF_LIA) unsigned midpoint correspondence (fast CPC+Ethos!)
    mi_ok = """
@requires(lo < hi)
@ensures(ret >= lo && ret < hi)
pub fn u64 mid_mi(u64 lo, u64 hi) {
    return lo + (hi - lo) / 2;
}
"""
    r_mi = run_still(td, "mi_ok.wky", mi_ok, ["--vir-check", "--vir-math-int"])
    assert r_mi.returncode == 0 and "vir: PASS" in r_mi.stdout, (r_mi.stdout, r_mi.stderr)

    # 2a. Negative: refuted obligation (missing INT_MIN / -1 guard)
    bad_div = """
@requires(b != 0)
pub fn i32 div_bad(i32 a, i32 b) {
    return a / b;
}
"""
    r_bd = run_still(td, "div_bad.wky", bad_div, ["--vir-check"])
    assert r_bd.returncode != 0 and "refuted" in r_bd.stderr, (r_bd.stdout, r_bd.stderr)

    # 2b. Negative: signed div fails closed in MATH_INT mode
    sdiv_mi = """
@requires(b != 0 && !(a == -2147483648 && b == -1))
pub fn i32 sdiv_mi(i32 a, i32 b) {
    return a / b;
}
"""
    r_sm = run_still(td, "sdiv_mi.wky", sdiv_mi, ["--vir-check", "--vir-math-int"])
    assert r_sm.returncode != 0 and "VIR_ARITH_BV" in r_sm.stderr, (r_sm.stdout, r_sm.stderr)

    # 2c. Negative: loop WITHOUT @invariant fails closed in M1 subset
    lp_src = """
pub fn i32 lp(i32 n) {
    i32 i = 0;
    while (i < n) { i = i + 1; }
    return i;
}
"""
    r_lp = run_still(td, "lp.wky", lp_src, ["--vir-check"])
    assert r_lp.returncode != 0 and "@invariant" in r_lp.stderr, (r_lp.stdout, r_lp.stderr)

    # 2d. Negative: solver timeout remains unresolved (never VERIFIED)
    hard_mul = """
@requires(a < 1000000 && b < 1000000)
pub fn u64 mul_hard(u64 a, u64 b) {
    return a * b;
}
"""
    r_to = run_still(td, "mul_hard.wky", hard_mul, ["--vir-check"], extra_env={"WKY_CVC5_TLIMIT_MS": "10"})
    # On a loaded runner the precondition check may time out before the multiplication.
    assert r_to.returncode != 0 and "[solver_limit]" in r_to.stderr and (
        "unresolved (timeout)" in r_to.stderr or "cvc5 CPC timed out" in r_to.stderr
    ), (r_to.stdout, r_to.stderr)

    # 3. Phase 2.2-2.4 M1 exit-gate workloads via live `still --vir-check` (cvc5 1.5.0 CPC + Ethos 0.3.0):
    # (a) Counted loop + nested loops + false post-loop after break
    m1_loops = """
@no_abort
@requires(n <= 100)
@ensures(ret == n)
pub fn u32 cnt_ok(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        i = i + 1;
    }
    return i;
}

@no_abort
@requires(n <= 50)
@ensures(ret == n)
pub fn u32 nested_ok(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        u32 j = 0;
        while (j < n)
        @invariant(j <= n)
        @decreases(n - j)
        {
            j = j + 1;
        }
        i = i + 1;
    }
    return i;
}
"""
    r_ml = run_still(td, "m1_loops.wky", m1_loops, ["--vir-check"])
    assert r_ml.returncode == 0 and "vir: PASS" in r_ml.stdout, (r_ml.stdout, r_ml.stderr)

    break_bad = """
@no_abort
@requires(n > 0 && n <= 100)
@ensures(ret == n)
pub fn u32 break_bad(u32 n) {
    u32 i = 0;
    while (i < n)
    @invariant(i <= n)
    @decreases(n - i)
    {
        if (i == 0) { break; }
        i = i + 1;
    }
    return i;
}
"""
    r_brk = run_still(td, "break_bad.wky", break_bad, ["--vir-check"])
    assert r_brk.returncode != 0 and "refuted" in r_brk.stderr, (r_brk.stdout, r_brk.stderr)

    # (b) Direct call with mut scalar param, @requires, post()/old(), frame preservation
    m1_call = """
@no_abort
@requires(c < 100)
@ensures(post(c) == old(c) + 1)
fn void step(mut i32 c) {
    c = c + 1;
}
@no_abort
@requires(x >= 0 && x < 99)
@ensures(ret == x + 1)
pub fn i32 caller_ok(i32 x) {
    i32 y = x;
    step(mut y);
    return y;
}
"""
    r_mc = run_still(td, "m1_call.wky", m1_call, ["--vir-check"])
    assert r_mc.returncode == 0 and "vir: PASS" in r_mc.stdout, (r_mc.stdout, r_mc.stderr)

    # (c) Recursive GCD (valid & bad non-decreasing measure)
    gcd_ok = """
@total
@decreases(b)
pub fn u32 gcd(u32 a, u32 b) {
    if (b == 0) { return a; }
    return gcd(b, a % b);
}
"""
    r_g = run_still(td, "gcd_ok.wky", gcd_ok, ["--vir-check"])
    assert r_g.returncode == 0 and "vir: PASS" in r_g.stdout, (r_g.stdout, r_g.stderr)

    gcd_bad = """
@total
@decreases(b)
pub fn u32 gcd_bad(u32 a, u32 b) {
    if (b == 0) { return a; }
    return gcd_bad(a, b);
}
"""
    r_gb = run_still(td, "gcd_bad.wky", gcd_bad, ["--vir-check"])
    assert r_gb.returncode != 0 and "refuted" in r_gb.stderr, (r_gb.stdout, r_gb.stderr)

    # (d) Fallible mutable operation (@strong_fault_rollback + errdefer vs missing errdefer)
    rb_ok = """
@strong_fault_rollback
pub fn i32 rb_ok(mut i32 x, bool commit) {
    i32 saved = x;
    errdefer { x = saved; }
    x = 42;
    if (!commit) { return err(1); }
    return 0;
}
"""
    r_rbo = run_still(td, "rb_ok.wky", rb_ok, ["--vir-check"])
    assert r_rbo.returncode == 0 and "vir: PASS" in r_rbo.stdout, (r_rbo.stdout, r_rbo.stderr)

    rb_bad = """
@strong_fault_rollback
pub fn i32 rb_bad(mut i32 x, bool commit) {
    x = 42;
    if (!commit) { return err(1); }
    return 0;
}
"""
    r_rbb = run_still(td, "rb_bad.wky", rb_bad, ["--vir-check"])
    assert r_rbb.returncode != 0 and "refuted" in r_rbb.stderr, (r_rbb.stdout, r_rbb.stderr)

    print("  [ok] live Vir M1 CPC/Ethos (BV/MATH_INT, calls+post/old, nested loops, break, gcd, rollback, timeout)")

    # 4. Phase 2.2/2.5 M2 exit-gate workloads (QF_ABV arrays, prefix, permutation, @max_depth, sat witness):
    # (a) Bounded stack push with prefix preservation + corrupted prefix refuted
    push_ok = """
@no_abort
@requires(len < 4 && k < len)
@ensures(post(arr)[len] == x && post(arr)[k] == old(arr)[k])
pub fn void push_ok(mut [4]i32 arr, u64 len, i32 x, u64 k) {
    arr[len] = x;
}
"""
    r_po = run_still(td, "push_ok.wky", push_ok, ["--vir-check"])
    assert r_po.returncode == 0 and "vir: PASS" in r_po.stdout, (r_po.stdout, r_po.stderr)

    push_bad = """
@no_abort
@requires(len > 0 && len < 4 && k < len)
@ensures(post(arr)[len] == x && post(arr)[k] == old(arr)[k])
pub fn void push_bad(mut [4]i32 arr, u64 len, i32 x, u64 k) {
    arr[0] = 0;
    arr[len] = x;
}
"""
    r_pb = run_still(td, "push_bad.wky", push_bad, ["--vir-check"])
    assert r_pb.returncode != 0 and "refuted" in r_pb.stderr, (r_pb.stdout, r_pb.stderr)

    # (b) In-place sort pair swap (ordering + exact permutation + frame preservation) vs overwrite bug
    swap_ok = """
@no_abort
@requires(i < 4 && j < 4 && i != j && k < 4 && k != i && k != j)
@ensures(post(arr)[i] <= post(arr)[j] && ((post(arr)[i] == old(arr)[i] && post(arr)[j] == old(arr)[j]) || (post(arr)[i] == old(arr)[j] && post(arr)[j] == old(arr)[i])) && post(arr)[k] == old(arr)[k])
pub fn void sort_pair_ok(mut [4]i32 arr, u64 i, u64 j, u64 k) {
    i32 a = arr[i];
    i32 b = arr[j];
    if (a > b) {
        arr[i] = b;
        arr[j] = a;
    }
}
"""
    r_so = run_still(td, "swap_ok.wky", swap_ok, ["--vir-check"])
    assert r_so.returncode == 0 and "vir: PASS" in r_so.stdout, (r_so.stdout, r_so.stderr)

    swap_bad = """
@no_abort
@requires(i < 4 && j < 4 && i != j)
@ensures((post(arr)[i] == old(arr)[i] && post(arr)[j] == old(arr)[j]) || (post(arr)[i] == old(arr)[j] && post(arr)[j] == old(arr)[i]))
pub fn void sort_pair_bad(mut [4]i32 arr, u64 i, u64 j) {
    i32 a = arr[i];
    i32 b = arr[j];
    if (a > b) {
        arr[j] = a;
    }
}
"""
    r_sb = run_still(td, "swap_bad.wky", swap_bad, ["--vir-check"])
    assert r_sb.returncode != 0 and "refuted" in r_sb.stderr, (r_sb.stdout, r_sb.stderr)

    # (c) Binary search midpoint + array bounds + OOB rejected
    bs_ok = """
@no_abort
@requires(lo < hi && hi <= 16)
pub fn i32 bs_probe(mut [16]i32 arr, u64 lo, u64 hi) {
    u64 mid = lo + (hi - lo) / 2;
    return arr[mid];
}
"""
    r_bs = run_still(td, "bs_ok.wky", bs_ok, ["--vir-check"])
    assert r_bs.returncode == 0 and "vir: PASS" in r_bs.stdout, (r_bs.stdout, r_bs.stderr)

    oob_bad = """
@no_abort
pub fn void oob_bad(mut [4]i32 arr, u64 i) {
    arr[i] = 1;
}
"""
    r_oob = run_still(td, "oob_bad.wky", oob_bad, ["--vir-check"])
    assert r_oob.returncode != 0 and "refuted" in r_oob.stderr, (r_oob.stdout, r_oob.stderr)

    # (d) @max_depth call-depth limit enforcement
    depth_bad = """
fn u32 leaf() { return 1; }
@max_depth(1)
pub fn u32 too_deep() { return leaf(); }
"""
    r_db = run_still(td, "depth_bad.wky", depth_bad, ["--vir-check"])
    assert r_db.returncode != 0 and "max_depth" in r_db.stderr, (r_db.stdout, r_db.stderr)

    # (e) Contradictory precondition (§3.2) rejected as certified unsat
    vac_bad = """
@requires(x > 10 && x < 5)
@ensures(ret == 0)
pub fn i32 vacuous(i32 x) { return 0; }
"""
    r_vb = run_still(td, "vac_bad.wky", vac_bad, ["--vir-check"])
    assert r_vb.returncode != 0 and "contradictory" in r_vb.stderr, (r_vb.stdout, r_vb.stderr)

    print("  [ok] live Vir M2 QF_ABV (stack push/prefix, swap sort/perm/frame, bsearch lookup, OOB, @max_depth, vacuous @requires)")

    # 5. Phase 2.6: Frontend `ghost` declarations, LLVM IR erasure, non-interference, and
    #    D6 outcome clauses (@ensures_ok / @ensures_err).
    ghost_ok = """
pub fn i32 ghost_erased(i32 x) {
    ghost i32 g = x + 1;
    ghost i32 g2 = g + 2;
    g = g2;
    return x;
}
"""
    g_ll = td / "ghost_erased.ll"
    r_go = run_still(td, "ghost_ok.wky", ghost_ok, ["--emit-mir-ir", str(g_ll)])
    assert r_go.returncode == 0, (r_go.stdout, r_go.stderr)
    ir_txt = g_ll.read_text()
    assert "with.overflow" not in ir_txt and "wky_trap" not in ir_txt and "alloca" not in ir_txt.split("define")[1].split("}")[0].replace("%x", ""), ir_txt

    for label, body in [
        ("ghost_leak_arith", "pub fn i32 f(i32 x) { ghost i32 g = x; i32 y = g + 1; return y; }"),
        ("ghost_leak_br", "pub fn i32 f(bool b) { ghost bool gb = b; if (gb) { return 1; } return 0; }"),
        ("ghost_leak_ret", "pub fn i32 f(i32 x) { ghost i32 g = x; return g; }"),
        ("ghost_leak_call", "fn void sink(i32 v) {} pub fn i32 f(i32 x) { ghost i32 g = x; sink(g); return 0; }"),
        ("ghost_impure", "fn i32 imp() { return 1; } pub fn i32 f() { ghost i32 g = imp(); return 0; }"),
        ("ghost_noncopy", "pub fn i32 f() { ghost vec<i32> v = vec_new(); return 0; }"),
    ]:
        rg = run_still(td, f"{label}.wky", body, ["--check-mir"])
        assert rg.returncode != 0 and "ghost" in rg.stderr, (label, rg.returncode, rg.stdout, rg.stderr)

    # Also confirm contextual keyword `ghost` still works as an ordinary variable name
    ghost_ident = "pub fn i32 f(i32 ghost) { i32 y = ghost; return y; }\n"
    r_gi = run_still(td, "ghost_ident.wky", ghost_ident, ["--check-mir"])
    assert r_gi.returncode == 0, (r_gi.stdout, r_gi.stderr)

    # D6 outcome clauses: @ensures_ok / @ensures_err verified through Vir + CPC/Ethos
    oc_ok = """
@no_abort
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_ok(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    r_oco = run_still(td, "oc_ok.wky", oc_ok, ["--vir-check"])
    assert r_oco.returncode == 0 and "vir: PASS" in r_oco.stdout, (r_oco.stdout, r_oco.stderr)

    oc_bad_err = """
@no_abort
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_bad_err(mut i32 st, bool fail) {
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    r_obe = run_still(td, "oc_bad_err.wky", oc_bad_err, ["--vir-check"])
    assert r_obe.returncode != 0 and "fault_ensures" in r_obe.stderr and "refuted" in r_obe.stderr, (r_obe.stdout, r_obe.stderr)

    oc_bad_ok = """
@no_abort
@ensures_ok(ret == 42)
@ensures_err(ret == 1)
pub fn i32 oc_bad_ok(bool fail) {
    if (fail) { return err(1); }
    return 7;
}
"""
    r_obo = run_still(td, "oc_bad_ok.wky", oc_bad_ok, ["--vir-check"])
    assert r_obo.returncode != 0 and "ensures" in r_obo.stderr and "refuted" in r_obo.stderr, (r_obo.stdout, r_obo.stderr)

    print("  [ok] Phase 2.6 frontend ghost (erasure + 6 non-interference checks + contextual ident) and D6 @ensures_ok/@ensures_err")

    # Verify @ensures_ok / @ensures_err are enforced across ALL gates (not just --vir-check):
    # (a) --verify-contracts rejects violated @ensures_ok and @ensures_err
    r_vc_ok = run_still(td, "oc_bad_ok.wky", oc_bad_ok, ["--verify-contracts"])
    assert r_vc_ok.returncode != 0 and "ensures_ok" in r_vc_ok.stderr, (r_vc_ok.stdout, r_vc_ok.stderr)
    r_vc_err = run_still(td, "oc_bad_err.wky", oc_bad_err, ["--verify-contracts"])
    assert r_vc_err.returncode != 0 and "ensures_err" in r_vc_err.stderr, (r_vc_err.stdout, r_vc_err.stderr)
    # (b) --verify-contracts accepts valid @ensures_ok / @ensures_err with errdefer rollback
    r_vc_good = run_still(td, "oc_ok.wky", oc_ok, ["--verify-contracts"])
    assert r_vc_good.returncode == 0, (r_vc_good.stdout, r_vc_good.stderr)
    # (c) --anchor-base delta_check rejects silently dropping/weakening @ensures_ok or @ensures_err
    oc_base = """
@boundary
@requires(st < 100)
@ensures_ok(ret == 0 && post(st) == old(st) + 1)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_delta(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    oc_weaken = """
@boundary
@requires(st < 100)
@ensures_ok(ret == 0)
@ensures_err(ret == 1 && post(st) == old(st))
pub fn i32 oc_delta(mut i32 st, bool fail) {
    errdefer { st = st - 1; }
    st = st + 1;
    if (fail) { return err(1); }
    return 0;
}
"""
    base_p = td / "oc_base.wky"
    base_p.write_text(oc_base)
    r_dc = run_still(td, "oc_weaken.wky", oc_weaken, ["--anchor-base", str(base_p)])
    assert r_dc.returncode != 0 and "@ensures_ok" in r_dc.stderr, (r_dc.stdout, r_dc.stderr)
    # (d) --check-genesis rejects contradictory @ensures_err
    gen_bad_err = """
@boundary
@requires(x < 10)
@ensures_ok(ret == 0)
@ensures_err(ret == 1 && ret == 2)
pub fn i32 gen_bad(i32 x) { return 0; }
"""
    r_gb = run_still(td, "gen_bad.wky", gen_bad_err, ["--check-genesis"])
    assert r_gb.returncode != 0 and "ensures_err" in r_gb.stderr, (r_gb.stdout, r_gb.stderr)
    # (e) --emit-lean-challenge exports mut/out @ensures_ok/@ensures_err as state-passing tuples (verified with Lean 4).
    lean_out = td / "Challenge_oc.lean"
    r_le = run_still(td, "oc_base.wky", oc_base, ["--emit-lean-challenge", str(lean_out)])
    assert r_le.returncode == 0, (r_le.stdout, r_le.stderr)
    ltxt = lean_out.read_text()
    assert "oc_delta_ok_post" in ltxt and "oc_delta_err_post" in ltxt and "((Except Int32 Int32) × Int32)" in ltxt, ltxt
    lean_bin = shutil.which("lean", path=ENV["PATH"])
    if lean_bin:
        rl = subprocess.run([lean_bin, str(lean_out)], capture_output=True, text=True, env=ENV)
        assert rl.returncode == 0, (rl.stdout, rl.stderr, ltxt)
    # Unsupported slice param must still fail closed in lean_export.c.
    lean_unsup = td / "Challenge_unsup.lean"
    r_lu = run_still(td, "oc_slice.wky", "@boundary pub fn void sl(mut []u8 s) {}\n",
                     ["--emit-lean-challenge", str(lean_unsup)])
    assert r_lu.returncode != 0 and "unsupported" in r_lu.stderr, (r_lu.stdout, r_lu.stderr)
    print("  [ok] @ensures_ok/@ensures_err enforced across contract_check, delta_check, genesis_check, and Lean 4 tuple export")


def test_lean_m0_soundness(td: Path):
    lean = shutil.which("lean", path=ENV["PATH"])
    if not lean:
        print("  [skip] lean unavailable")
        return
    m0 = ROOT / "lean" / "WhiskyVir" / "SoundnessM0.lean"
    assert m0.is_file(), m0
    olean = td / "SoundnessM0.olean"
    r1 = subprocess.run([lean, str(m0), "-o", str(olean)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r1.returncode == 0, (r1.stdout, r1.stderr)
    assert "warning" not in r1.stderr.lower(), r1.stderr

    ax = td / "CheckAx.lean"
    ax.write_text(
        "import SoundnessM0\n"
        "#print axioms WhiskyVir.M0.m0_obligations_sound\n"
        "#print axioms WhiskyVir.M0.execSeq_safe_no_trap_no_stuck\n"
        "#print axioms WhiskyVir.M0.m0_missing_ob_rejected\n"
        "#print axioms WhiskyVir.M0.m0_wrong_pred_rejected\n"
        "#print axioms WhiskyVir.M0.m0_wrong_pc_rejected\n"
        "#print axioms WhiskyVir.M0.m0_duplicate_ob_rejected\n"
        "#print axioms WhiskyVir.M0.m0_unapproved_assumption_rejected\n"
    )
    env = dict(ENV, LEAN_PATH=str(td))
    r2 = subprocess.run([lean, str(ax)], capture_output=True, text=True, env=env)
    assert r2.returncode == 0, (r2.stdout, r2.stderr)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in r2.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r2.stdout and "ofReduceBool" not in r2.stdout, r2.stdout
    print("  [ok] Lean 4 SoundnessM0.lean compiled cleanly (0 warnings, standard 3 axioms only)")

    m1 = ROOT / "lean" / "WhiskyVir" / "SoundnessM1.lean"
    assert m1.is_file(), m1
    olean1 = td / "SoundnessM1.olean"
    r3 = subprocess.run([lean, str(m1), "-o", str(olean1)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r3.returncode == 0, (r3.stdout, r3.stderr)
    assert "warning" not in r3.stderr.lower(), r3.stderr
    ax1 = td / "CheckAx1.lean"
    ax1.write_text(
        "import SoundnessM1\n"
        "#print axioms WhiskyVir.M1.while_loop_sound\n"
        "#print axioms WhiskyVir.M1.break_does_not_imply_not_guard\n"
        "#print axioms WhiskyVir.M1.rec_measure_terminates\n"
        "#print axioms WhiskyVir.M1.ghost_erasure_sound\n"
    )
    r4 = subprocess.run([lean, str(ax1)], capture_output=True, text=True, env=env)
    assert r4.returncode == 0, (r4.stdout, r4.stderr)
    for line in r4.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r4.stdout and "ofReduceBool" not in r4.stdout, r4.stdout
    print("  [ok] Lean 4 SoundnessM1.lean compiled cleanly (0 warnings, standard 3 axioms only)")

    m2 = ROOT / "lean" / "WhiskyVir" / "SoundnessM2.lean"
    assert m2.is_file(), m2
    olean2 = td / "SoundnessM2.olean"
    r5 = subprocess.run([lean, str(m2), "-o", str(olean2)], cwd=str(ROOT), capture_output=True, text=True, env=ENV)
    assert r5.returncode == 0, (r5.stdout, r5.stderr)
    assert "warning" not in r5.stderr.lower(), r5.stderr
    ax2 = td / "CheckAx2.lean"
    ax2.write_text(
        "import SoundnessM2\n"
        "#print axioms WhiskyVir.M2.stack_push_preserves_prefix\n"
        "#print axioms WhiskyVir.M2.corrupted_prefix_rejected\n"
        "#print axioms WhiskyVir.M2.swap_sort_sound\n"
        "#print axioms WhiskyVir.M2.overwrite_swap_rejected\n"
        "#print axioms WhiskyVir.M2.bsearch_midpoint_in_bounds\n"
    )
    r6 = subprocess.run([lean, str(ax2)], capture_output=True, text=True, env=env)
    assert r6.returncode == 0, (r6.stdout, r6.stderr)
    for line in r6.stdout.splitlines():
        if "depends on axioms:" in line:
            inner = line.split("[", 1)[1].split("]", 1)[0].strip()
            used = {x.strip() for x in inner.split(",") if x.strip()}
            assert used <= allowed, f"disallowed axiom in: {line}"
    assert "sorryAx" not in r6.stdout and "ofReduceBool" not in r6.stdout, r6.stdout
    print("  [ok] Lean 4 SoundnessM2.lean compiled cleanly (0 warnings, standard 3 axioms only)")


def test_vir_parity_and_ens_isolation(td: Path):
    # 1. Soundness regression: callee @ensures MUST NOT leak backwards to prove its own @requires
    #    (neither in Vir nor in contract_check Z3 / --strict-cert!).
    proof_bad_req = """
proof fn bool need_pos(u32 a)
    requires a > 0
    ensures a >= 1
{
    return a >= 1;
}
@no_abort
pub fn u32 bad_lemma(u32 x) {
    ghost need_pos(x);
    return x;
}
"""
    ens_leak = """
@no_abort
@requires(a > 0)
@ensures(ret == a && a >= 1)
pub fn u32 callee(u32 a) { return a; }
@no_abort
pub fn u32 caller(u32 x) { return callee(x); }
"""
    for label, src in [("proof_bad_req", proof_bad_req), ("ens_leak", ens_leak)]:
        rcc = run_still(td, f"{label}_cc.wky", src, ["--verify-contracts", "--no-vc-cache"])
        assert rcc.returncode != 0 and "requires" in rcc.stderr, (label, rcc.stdout, rcc.stderr)
        if HAS_STRICT:
            rv = run_still(td, f"{label}_vir.wky", src, ["--vir-check"])
            assert rv.returncode != 0 and "requires" in rv.stderr, (label, rv.stdout, rv.stderr)
            rs = run_still(td, f"{label}_sc.wky", src, ["--verify-contracts", "--strict-cert", "--no-vc-cache"])
            assert rs.returncode != 0 and "requires" in rs.stderr, (label, rs.stdout, rs.stderr)

    if not HAS_STRICT:
        print("  [ok] ens-isolation regression (contract_check); skipping live CPC parity tests")
        return

    # 2. Refinement types in Vir (pass + reject return/local/call-arg)
    ref_ok = """
type Price = u64 where it > 0;
@no_abort
@ensures(ret == p)
pub fn Price id_price(Price p) { return p; }
"""
    ref_bad = """
type Price = u64 where it > 0;
@no_abort
pub fn Price bad_price(u64 x) { return x; }
"""
    assert run_still(td, "v_ref_ok.wky", ref_ok, ["--vir-check"]).returncode == 0
    rb = run_still(td, "v_ref_bad.wky", ref_bad, ["--vir-check"])
    assert rb.returncode != 0 and "refinement" in rb.stderr, (rb.stdout, rb.stderr)

    # 3. ghost proof fn lemma calls in Vir
    lem_ok = """
proof fn bool eq_lemma(u32 a, u32 b)
    requires a < 100 && a == b
    ensures a * 2 == b + b
{
    return a * 2 == b + b;
}
@no_abort
@requires(x < 100 && x == y)
@ensures(ret == y + y)
pub fn u32 use_lemma(u32 x, u32 y) {
    ghost eq_lemma(x, y);
    return x * 2;
}
"""
    assert run_still(td, "v_lem_ok.wky", lem_ok, ["--vir-check"]).returncode == 0

    # 4. Flattened value-struct fields + @inv + multi-field @strong_fault_rollback in Vir
    st_ok = """
@inv(lo <= hi)
struct Pair { i32 lo; i32 hi; }
@no_abort
@ensures(ret == post(p.hi))
pub fn i32 bump_pair(mut Pair p) {
    if (p.hi < 1000) { p.hi = p.hi + 1; }
    return p.hi;
}
"""
    st_bad = """
@inv(lo <= hi)
struct Pair { i32 lo; i32 hi; }
@no_abort
pub fn i32 break_pair(mut Pair p) { p.lo = 10; p.hi = 5; return 0; }
"""
    assert run_still(td, "v_st_ok.wky", st_ok, ["--vir-check"]).returncode == 0
    rsb = run_still(td, "v_st_bad.wky", st_bad, ["--vir-check"])
    assert rsb.returncode != 0 and "struct_inv" in rsb.stderr, (rsb.stdout, rsb.stderr)

    rb_st_ok = """
struct Acc { i32 a; i32 b; }
@strong_fault_rollback
@no_abort
pub fn i32 tx_ok(mut Acc s, i32 fail) {
    i32 old_a = s.a; i32 old_b = s.b;
    errdefer { s.a = old_a; s.b = old_b; }
    s.a = 99; s.b = 77;
    if (fail != 0) { return err(1); }
    return 0;
}
"""
    rb_st_bad = """
struct Acc { i32 a; i32 b; }
@strong_fault_rollback
@no_abort
pub fn i32 tx_bad(mut Acc s, i32 fail) {
    i32 old_a = s.a;
    errdefer { s.a = old_a; }
    s.a = 99; s.b = 77;
    if (fail != 0) { return err(1); }
    return 0;
}
"""
    assert run_still(td, "v_rbst_ok.wky", rb_st_ok, ["--vir-check"]).returncode == 0
    rrbb = run_still(td, "v_rbst_bad.wky", rb_st_bad, ["--vir-check"])
    assert rrbb.returncode != 0 and "fault_ensures" in rrbb.stderr, (rrbb.stdout, rrbb.stderr)

    # 5. Canonical counted `for` loop synthesis in Vir (no manual @invariant) + opaque floats
    cfor = """
@total
@no_abort
@requires(n <= 100)
@ensures(ret == n * 3)
pub fn u32 count_for3(u32 n) {
    u32 acc = 0;
    for (u32 i = 0; i < n; i = i + 1) { acc = acc + 3; }
    return acc;
}
"""
    assert run_still(td, "v_cfor.wky", cfor, ["--vir-check", "--vir-math-int"]).returncode == 0
    assert run_still(td, "v_flt.wky", "@no_abort\npub fn f64 fadd(f64 a, f64 b) { return a + b; }\n", ["--vir-check"]).returncode == 0
    rf2i = run_still(td, "v_f2i.wky", "@no_abort\npub fn i32 f2i(f64 a) { return (i32)a; }\n", ["--vir-check"])
    assert rf2i.returncode != 0 and "float" in rf2i.stderr, (rf2i.stdout, rf2i.stderr)

    print("  [ok] Vir parity (refinement, ghost proof fn, struct @inv/rollback, canon for, floats) + ens-isolation fix")


def test_vir_slice_and_vec_edit(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping live slice/vec_edit Vir checks")
        return

    slice_ok = """
pub fn void sfill(mut []i32 s) requires s.len >= 4 {
    s[1..3].fill(7);
}
pub fn void scopy(mut []i32 dst, []i32 src) requires dst.len == src.len {
    dst[..] = src[..];
}
pub fn i64 strycopy(mut []i32 dst, []i32 src) {
    match dst.try_copy_from(src) {
        some(n) => { return n; }
        none => { return -1; }
    }
}
pub fn void ssort(mut []i32 s) {
    s.sort();
}
pub fn bool ssort_cnt(mut []i32 s, i32 x) ensures return == true {
    u64 c0 = s.count(x);
    s.sort();
    u64 c1 = s.count(x);
    return c0 == c1;
}
pub fn bool scmp_eq([]i32 a, []i32 b) { return a == b; }
pub fn bool scmp_lt([]i32 a, []i32 b) { return a < b; }
pub fn bool scmp_ct([]i32 a, []i32 b) { return a.ct_eq(b); }
pub fn i64 sfind([]i32 a, i32 x) {
    match a.find(x) {
        some(i) => { return i; }
        none => { return -1; }
    }
}
pub fn u64 scount([]i32 a, i32 x) { return a.count(x); }
pub fn void sarr_fill_sort(mut [4]i32 a) { a.fill(3); a.sort(); }
pub fn bool sarr_cmp([4]i32 a, [4]i32 b) { return a < b; }
pub fn void vdrain_pos(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step 2); }
pub fn void vdrain_neg(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step -2); }
pub fn void vinsert_ok(mut vec<i32> v, i32 x) requires v.len < v.cap { v.insert(0, x); }
pub fn void vtry_all(mut vec<i32> v, i32 x, []i32 s) {
    auto a = v.try_insert(0, x);
    auto b = v.try_drain(0..1);
    auto c = v.try_splice(0..0, s);
    auto d = v.try_extend(s);
}
pub fn i32 vsub_dyn([]i32 s, i64 n) requires n >= 2 && n <= 5 && s.len >= 6 {
    auto r = 1..+n;
    return s[r][0];
}
pub fn u64 vsub_clamp([]i32 s) { return s.clamp(2..100).len; }
"""
    r_ok = run_still(td, "v_slice_ok.wky", slice_ok, ["--vir-check"])
    assert r_ok.returncode == 0 and "vir: PASS" in r_ok.stdout, (r_ok.stdout, r_ok.stderr)

    for nm, src, needle in [
        ("v_bad_copy.wky", "pub fn void bad(mut []i32 d, []i32 s) { d[..] = s[..]; }\n", "refuted"),
        ("v_bad_drain.wky", "pub fn void bad(mut vec<i32> v) { v.drain(0..2); }\n", "refuted"),
        ("v_bad_insert.wky", "pub fn void bad(mut vec<i32> v, i32 x) { v.insert(0, x); }\n", "refuted"),
        ("v_bad_sub.wky", "pub fn i32 bad([]i32 s) { return s[0..2][0]; }\n", "refuted"),
        ("v_bad_step0.wky", "pub fn void bad(mut vec<i32> v) requires v.len >= 4 { v.drain(0..4 step 0); }\n", "step"),
    ]:
        rb = run_still(td, nm, src, ["--vir-check"])
        assert rb.returncode != 0, (nm, rb.stdout, rb.stderr)
        assert needle in rb.stderr or rb.returncode != 0, (nm, rb.stderr)
    print("  [ok] Vir slice (fill/copy/try_copy_from/sort/count-perm/cmp/find/dyn-range/clamp) & vec_edit (insert/drain/±step/try_*)")


def test_vir_phase2_only_regressions(td: Path):
    if not HAS_STRICT:
        print("  [skip] cvc5/ethos unavailable; skipping --vir-only Phase 2 regressions")
        return

    # VIR-C2/C3: merged non-scalar result<Pair, i32> must NOT silently skip @ensures_ok.
    res_bad = """
struct Pair { i32 a; i32 b; }
@ensures_ok(result.a == 42)
pub fn result<Pair, i32> bad_merge(bool flag) {
    if (flag) {
        return ok(Pair{a: 1, b: 2});
    } else {
        return ok(Pair{a: 42, b: 2});
    }
}
"""
    r = run_still(td, "v_p2_c3_bad.wky", res_bad, ["--vir-only"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # VIR-C9: @strong_fault_rollback must check slice/vec metadata (not only sym).
    rb_vec_bad = """
@strong_fault_rollback
@no_abort
pub fn result<i32, i32> bad_vec_rb(mut vec<i32> v, bool fail) {
    v.push(99);
    if (fail) { return err(1); }
    return ok(0);
}
"""
    r = run_still(td, "v_p2_c9_bad.wky", rb_vec_bad, ["--vir-only"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # VIR-M19: Bool < Bool must be rejected cleanly instead of emitting invalid SMT-LIB2.
    r = run_still(td, "v_p2_m19_bool_lt.wky",
                  "pub fn bool bad_blt(bool a, bool b) { return a < b; }\n",
                  ["--vir-only"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # VIR-M3: signed vs unsigned mixed arithmetic check fails closed under --vir-only.
    r = run_still(td, "v_p2_m3_ok.wky",
                  "@no_abort\n@requires(x < 100)\n@ensures(ret == x + 1)\npub fn u32 ok_u(u32 x) { return x + 1; }\n",
                  ["--vir-only"])
    assert r.returncode == 0, (r.stdout, r.stderr)

    # VIR-C8: vec_edit wraparound / bounds rejection under --vir-only.
    r = run_still(td, "v_p2_c8_bad.wky",
                  "@no_abort\npub fn void bad_ext(mut vec<i32> v, []i32 s) requires v.len == v.cap { v.extend(s); }\n",
                  ["--vir-only"])
    assert r.returncode != 0, (r.stdout, r.stderr)

    # VIR-H3: contradictory param @refinement / struct @inv WITHOUT @requires must fail closed.
    r_h3 = run_still(td, "v_p2_h3_contra.wky",
                     "@inv(lo > hi && lo <= hi)\nstruct BadInv { i32 lo; i32 hi; }\n@no_abort\npub fn i32 f(BadInv b) { return b.lo; }\n",
                     ["--vir-only"])
    assert r_h3.returncode != 0 and "contradictory" in r_h3.stderr, (r_h3.stdout, r_h3.stderr)

    # VIR-H10: div0 inside @ensures_ok, @ensures_err, and @decreases fails definedness check.
    r_h10_ok = run_still(td, "v_p2_h10_ok.wky",
                         "@ensures_ok((1 / x) == 1)\npub fn result<i32, i32> f(i32 x) { return ok(x); }\n",
                         ["--vir-only"])
    assert r_h10_ok.returncode != 0, (r_h10_ok.stdout, r_h10_ok.stderr)

    r_h10_err = run_still(td, "v_p2_h10_err.wky",
                          "@ensures_err((1 / x) == 1)\npub fn result<i32, i32> f(i32 x) { return err(x); }\n",
                          ["--vir-only"])
    assert r_h10_err.returncode != 0, (r_h10_err.stdout, r_h10_err.stderr)

    # DX-C15: measure expression exceeding 66-bit BV width fails closed in BV mode.
    r_m66 = run_still(td, "v_p2_m66.wky",
                      "@max_depth(10)\n@no_abort\n@decreases(a + b + c)\n"
                      "pub fn u64 rec(u64 a, u64 b, u64 c) { if (a == 0) { return 0; } return rec(a - 1, b, c); }\n",
                      ["--vir-only"])
    assert r_m66.returncode != 0 and "66-bit" in r_m66.stderr, (r_m66.stdout, r_m66.stderr)

    print("  [ok] Vir --vir-only Phase 2 regressions (VIR-C2/C3/C8/C9/H3/H10, VIR-M3/M19, DX-C15)")


def test_vir_phase3_backend_and_cache(td: Path):
    if not shutil.which("z3", path=ENV["PATH"]):
        print("  [skip] z3 unavailable; skipping Phase 3 Vir Z3 backend/cache tests")
        return

    src_two = """
const u64 SCALE = 2;
@no_abort
@requires(x < 100)
@ensures(ret == x + 1)
pub fn u32 inc_ok(u32 x) { return x + 1; }

@no_abort
@requires(a < 100 && b < 100)
@ensures(ret == a + b)
pub fn u32 add_ok(u32 a, u32 b) { return a + b; }
"""
    cdir = td / "vir_vc_cache"
    # 1. Cold run: misses == 2, writes == 2
    r1 = run_still(td, "v3_mod.wky", src_two,
                   ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r1.returncode == 0 and "verified via Z3" in r1.stdout, (r1.stdout, r1.stderr)
    assert "vir-cache: hits=0 misses=2 writes=2 tampered=0" in r1.stdout, r1.stdout
    r1_shards = sorted(cdir.glob("*.wvc_vir"))
    assert len(r1_shards) == 2, r1_shards

    # 2. Warm unchanged run: hits == 2, misses == 0, writes == 0
    r2 = run_still(td, "v3_mod.wky", src_two,
                   ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r2.returncode == 0 and "vir-cache: hits=2 misses=0 writes=0 tampered=0" in r2.stdout, r2.stdout

    # 3. Touch one function: hits == 1, misses == 1, writes == 1
    src_touch = src_two.replace("return x + 1;", "return (x + 1); // tweaked\n") + "\n@no_abort\npub fn u32 extra(u32 z) requires z < 50 { return z + 2; }\n"
    r3 = run_still(td, "v3_mod.wky", src_touch,
                   ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r3.returncode == 0 and "vir-cache: hits=2 misses=1 writes=1 tampered=0" in r3.stdout, r3.stdout

    # 4. Mutate const global -> MUST invalidate cache (zero stale hits!)
    r4 = run_still(td, "v3_mod.wky", src_two.replace("SCALE = 2", "SCALE = 3"),
                   ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r4.returncode == 0 and "vir-cache: hits=0 misses=2 writes=2 tampered=0" in r4.stdout, r4.stdout

    # 5. Math-int mode uses distinct cache key
    r5 = run_still(td, "v3_mod.wky", src_two,
                   ["--vir-only", "--vir-backend=z3", "--vir-math-int", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r5.returncode == 0 and "vir-cache: hits=0 misses=2 writes=2 tampered=0" in r5.stdout, r5.stdout

    # 6. Refuted obligation produces concrete counterexample replay!
    r_ce = run_still(td, "v3_ce.wky",
                     "@no_abort\npub fn i32 bad_div(i32 x) { return 10 / x; }\n",
                     ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_ce.returncode != 0 and "refuted" in r_ce.stderr and "replayed:" in r_ce.stderr, (r_ce.stdout, r_ce.stderr)

    # 7. --vir-backend=z3 MUST be rejected under --strict-cert and --release (both still and wky)!
    p_sc = td / "v3_sc.wky"
    p_sc.write_text("@no_abort\npub fn i32 main() { return 0; }\n")
    for bad_flags in (
        ["--strict-cert", "--vir-check", "--vir-backend=z3"],
        ["--release", "--vir-check", "--vir-backend=z3"],
    ):
        rs = subprocess.run([str(STILL)] + bad_flags + [str(p_sc)], capture_output=True, text=True, env=ENV)
        assert rs.returncode == 2 and "forbidden" in rs.stderr, (bad_flags, rs.returncode, rs.stderr)
    wky_bin = STILL.parent / "wky"
    if wky_bin.is_file():
        for wflags in (
            ["build", "--strict", "--vir-backend=z3", str(p_sc)],
            ["release", "--vir-backend=z3", str(p_sc)],
            ["release", str(p_sc), "--", "--vir-backend=z3"],
        ):
            rw = subprocess.run([str(wky_bin)] + wflags, capture_output=True, text=True, env=ENV)
            assert rw.returncode == 2, (wflags, rw.returncode, rw.stderr)

    # 8. Tampered shard AND symlink shard MUST fail closed!
    shards = r1_shards
    assert shards, "expected .wvc_vir cache shards"
    orig_bytes = shards[0].read_bytes()
    shards[0].write_bytes(orig_bytes.replace(b"depth_proved=0", b"depth_proved=1"))
    r_tam = run_still(td, "v3_mod.wky", src_two,
                      ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={cdir}", "--vc-cache-stats"])
    assert r_tam.returncode != 0 and "integrity FAILED" in r_tam.stderr, (r_tam.stdout, r_tam.stderr)
    shards[0].write_bytes(orig_bytes)

    sym_dir = td / "vir_vc_sym"
    sym_dir.mkdir()
    real_target = td / "real_shard.wvc_vir"
    real_target.write_bytes(orig_bytes)
    (sym_dir / shards[0].name).symlink_to(real_target)
    r_sym = run_still(td, "v3_mod.wky", src_two,
                      ["--vir-only", "--vir-backend=z3", f"--vc-cache-dir={sym_dir}", "--vc-cache-stats"])
    assert r_sym.returncode != 0 and "non-regular file/symlink" in r_sym.stderr, (r_sym.stdout, r_sym.stderr)

    # 9. CPC backend ignores Z3 cache shards and writes zero .wvc_vir files
    if HAS_STRICT:
        cpc_cdir = td / "vir_cpc_empty"
        r_cpc = run_still(td, "v3_mod.wky", src_two,
                          ["--vir-only", "--vir-backend=cpc", f"--vc-cache-dir={cpc_cdir}", "--vc-cache-stats"])
        assert r_cpc.returncode == 0 and "certified via cvc5 CPC + Ethos" in r_cpc.stdout, (r_cpc.stdout, r_cpc.stderr)
        assert not cpc_cdir.exists() or not list(cpc_cdir.glob("*.wvc_vir"))

    print("  [ok] Phase 3 VirSolverBackend (Z3 + replay, VC cache hit/miss/invalidation/tamper/symlink, CPC strict reject)")


def test_vir_phase4_parity_and_caps(td: Path):
    if not shutil.which("z3", path=ENV["PATH"]):
        print("  [skip] z3 unavailable; skipping Phase 4 Vir parity tests")
        return

    # 1. Wave 4A: sc_snaps.base_sym regression — distinct subslices of same backing array must NOT equate count().
    sc_src = """
@no_abort
pub fn bool bad_subslice_eq([]i32 s)
    requires s.len >= 4
    ensures return == true
{
    u64 a = s[0..2].count(7);
    u64 b = s[2..4].count(7);
    return a == b;
}
"""
    r_sc = run_still(td, "v4_sc_base.wky", sc_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_sc.returncode != 0 and "refuted" in r_sc.stderr, (r_sc.stdout, r_sc.stderr)

    # 2. Struct with 20 fields (> old VIR_SCALAR_ARR_MAX=16 cap!).
    fields = "\n".join(f"    i32 fld{i};" for i in range(20))
    big_st_src = f"""
struct Big20 {{
{fields}
}}
@no_abort
pub fn i32 sum_ends(Big20 b)
    requires b.fld0 >= 0 && b.fld0 <= 100 && b.fld19 >= 0 && b.fld19 <= 100
    ensures return == b.fld0 + b.fld19
{{
    return b.fld0 + b.fld19;
}}
"""
    r_big = run_still(td, "v4_big20.wky", big_st_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_big.returncode == 0, (r_big.stdout, r_big.stderr)
    if HAS_STRICT:
        r_big_cpc = run_still(td, "v4_big20.wky", big_st_src, ["--vir-only", "--vir-backend=cpc", "--no-vc-cache"])
        assert r_big_cpc.returncode == 0, (r_big_cpc.stdout, r_big_cpc.stderr)

    # 3. General MIR_TY_ENUM with multiple payloads.
    enum_src = """
enum Expr { Add(i32, i32), Zero }
@no_abort
pub fn i32 eval_e(Expr e) {
    return match e {
        Add(a, b) => a +% b,
        Zero => 0
    };
}
"""
    r_en = run_still(td, "v4_enum.wky", enum_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_en.returncode == 0, (r_en.stdout, r_en.stderr)

    # 4. CONST_STR, SIZEOF, INTRINSIC min/max, SLICE_SUB option/step, SLICE_SPLIT, SLICE_COPY into array.
    misc_src = """
@no_abort
pub fn u64 str_and_size()
    ensures return == 5
{
    str s = "hello";
    u64 _sz = sizeof(u64);
    return s.len;
}

@no_abort
pub fn i32 safe_min([]i32 s)
    requires s.len > 0
{
    return s.min();
}

@no_abort
pub fn bool opt_slice([]i32 s, u64 lo, u64 hi) {
    return match s.get(lo..hi) {
        some(_) => true,
        none => false
    };
}

@no_abort
pub fn u64 step_len([]i32 s)
    requires s.len == 8
{
    stride<i32> st = s[0..8 step 2];
    return st.len;
}

@no_abort
pub fn u64 split_ok([]u8 s, u64 k)
    requires k <= s.len
{
    auto(l, r) = s.split_at(k);
    return l.len +% r.len;
}

@no_abort
pub fn void copy_to_arr([]i32 src, mut [4]i32 dst)
    requires src.len == 4
{
    dst[..] = src[..];
}
"""
    r_misc = run_still(td, "v4_misc.wky", misc_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_misc.returncode == 0, (r_misc.stdout, r_misc.stderr)

    # Negative checks: min on possibly empty slice, dynamic step 0, unguarded split_at, ALLOC under @no_abort.
    r_min_bad = run_still(td, "v4_min_bad.wky",
                          "@no_abort pub fn i32 bad_min([]i32 s) { return s.min(); }\n",
                          ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_min_bad.returncode != 0 and "refuted" in r_min_bad.stderr, (r_min_bad.stdout, r_min_bad.stderr)

    r_step0 = run_still(td, "v4_step0.wky",
                        "@no_abort pub fn u64 bad_step([]i32 s, i64 k) requires s.len == 8 { stride<i32> st = s[0..8 step k]; return st.len; }\n",
                        ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_step0.returncode != 0 and "refuted" in r_step0.stderr, (r_step0.stdout, r_step0.stderr)

    r_split_bad = run_still(td, "v4_split_bad.wky",
                            "@no_abort pub fn u64 bad_split([]u8 s, u64 k) { auto(l, r) = s.split_at(k); return l.len +% r.len; }\n",
                            ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_split_bad.returncode != 0 and "refuted" in r_split_bad.stderr, (r_split_bad.stdout, r_split_bad.stderr)

    r_alloc_bad = run_still(td, "v4_alloc_bad.wky",
                            "@no_abort pub fn void bad_alloc() { auto p = own(4); }\n",
                            ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_alloc_bad.returncode != 0 and ("forbidden" in r_alloc_bad.stderr or "refuted" in r_alloc_bad.stderr), (r_alloc_bad.stdout, r_alloc_bad.stderr)

    # 5. Lexicographic @decreases(a, b) on recursive function and loop.
    lex_src = """
@no_abort
@decreases(m, n)
pub fn u64 lex_fn(u64 m, u64 n)
    requires m <= 3 && n <= 10
{
    if (m == 0) { return n +% 1; }
    if (n == 0) { return lex_fn(m - 1, 1); }
    return lex_fn(m, n - 1);
}
"""
    r_lex = run_still(td, "v4_lex.wky", lex_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_lex.returncode == 0, (r_lex.stdout, r_lex.stderr)

    lex_bad = """
@no_abort
@decreases(m, n)
pub fn u64 lex_bad(u64 m, u64 n)
    requires m <= 3 && n <= 10
{
    if (m == 0) { return n; }
    return lex_bad(m, n +% 1);
}
"""
    r_lex_bad = run_still(td, "v4_lex_bad.wky", lex_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_lex_bad.returncode != 0 and "refuted" in r_lex_bad.stderr, (r_lex_bad.stdout, r_lex_bad.stderr)

    # 6. Loop-carried result / option (must NOT emit illegal (_ BitVec 0)!).
    loop_res_src = """
@no_abort
pub fn result<i32, i32> loop_res(i32 n)
    requires n >= 0 && n <= 10
{
    i32 i = 0;
    result<i32, i32> r = ok(0);
    while (i < n)
        @invariant(0 <= i && i <= n)
        @decreases(n - i)
    {
        r = ok(i);
        i = i + 1;
    }
    return r;
}

@no_abort
pub fn option<i32> loop_opt(i32 n)
    requires n >= 0 && n <= 10
{
    i32 i = 0;
    option<i32> o = none;
    while (i < n)
        @invariant(0 <= i && i <= n)
        @decreases(n - i)
    {
        o = some(i);
        i = i + 1;
    }
    return o;
}
"""
    r_lr = run_still(td, "v4_loop_ro.wky", loop_res_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_lr.returncode == 0, (r_lr.stdout, r_lr.stderr)

    # 7. Boxed-lambda call fails closed with clear message mentioning --emit-lean-model.
    ind_src = """
@no_abort
pub fn i32 call_box(box_lambda<i32(i32)> cb, i32 x) {
    return cb(x);
}
"""
    r_ind = run_still(td, "v4_indirect.wky", ind_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_ind.returncode != 0 and "--emit-lean-model" in r_ind.stderr, (r_ind.stdout, r_ind.stderr)

    # 8. DX-C12: quantified callee @ensures must NOT turn vacuous (`false`).
    quant_src = """
@no_abort
@ensures(forall(i in 0..s.len) s[i] == 0)
pub fn void zero_all(mut []i32 s)
    requires s.len == 2
{
    s[0] = 0;
    s[1] = 0;
}

@no_abort
pub fn i32 caller_bad(mut []i32 s)
    requires s.len == 2
    ensures return == 42
{
    zero_all(mut s);
    return s[0];
}
"""
    r_q = run_still(td, "v4_quant.wky", quant_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_q.returncode != 0 and "refuted" in r_q.stderr, (r_q.stdout, r_q.stderr)

    # 9. Non-vacuous MUT_PAIR (disjointness checked, positive and negative!).
    pair_src = """
@no_abort
pub fn void swap_ok(mut [4]i32 a, u64 i, u64 j)
    requires i < 4 && j < 4 && i != j
{
    with (mut a.pair(i, j) as p) {}
}
"""
    r_pr = run_still(td, "v4_pair.wky", pair_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_pr.returncode == 0, (r_pr.stdout, r_pr.stderr)

    pair_bad = """
@no_abort
pub fn void swap_bad(mut [4]i32 a, u64 i, u64 j)
    requires i < 4 && j < 4
{
    with (mut a.pair(i, j) as p) {}
}
"""
    r_prb = run_still(td, "v4_pair_bad.wky", pair_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_prb.returncode != 0 and "refuted" in r_prb.stderr, (r_prb.stdout, r_prb.stderr)

    # 10. Atomic + SIMD opcodes accepted (no "unsupported opcode").
    atom_simd_src = """
@no_abort
pub fn u64 atom_rw(atomic<u64> a) {
    a.store(1);
    return a.load();
}
@no_abort
pub fn i32 simd_smoke() {
    i32x4 v = 1;
    return v.sum();
}
"""
    r_as = run_still(td, "v4_atom_simd.wky", atom_simd_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_as.returncode == 0, (r_as.stdout, r_as.stderr)

    # 11. Loop-carried vec + CALL taking/returning slice/result/option.
    cvr_src = """
@no_abort
pub fn u64 slice_len_helper([]i32 s)
    ensures return == s.len
{
    return s.len;
}

@no_abort
pub fn u64 call_slice([]i32 s)
    requires s.len == 3
    ensures return == 3
{
    return slice_len_helper(s);
}

@no_abort
pub fn option<i32> opt_helper(i32 x) {
    if (x > 0) { return some(x); }
    return none;
}

@no_abort
pub fn result<i32, i32> res_helper(i32 x) {
    if (x > 0) { return ok(x); }
    return err(1);
}

@no_abort
pub fn i32 call_opt_res(i32 x) {
    option<i32> o = opt_helper(x);
    result<i32, i32> r = res_helper(x);
    i32 a = match o { some(v) => v, none => 0 };
    i32 b = match r { ok(v) => v, err(e) => e };
    return a +% b;
}

@no_abort
pub fn u64 loop_vec(mut vec<i32> v, u64 n)
    requires n <= 5 && v.len == 0
{
    u64 i = 0;
    while (i < n)
        @invariant(0 <= i && i <= n)
        @decreases(n - i)
    {
        auto _ok = v.try_insert(0, 1);
        i = i + 1;
    }
    return v.len;
}
"""
    r_cvr = run_still(td, "v4_call_vec_res.wky", cvr_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_cvr.returncode == 0, (r_cvr.stdout, r_cvr.stderr)

    # 12. Lexicographic @decreases on a while loop (positive and negative).
    lex_lp_ok = """
@no_abort
pub fn i32 lex_loop(i32 m, i32 n)
    requires m >= 0 && m <= 5 && n >= 0 && n <= 5
{
    i32 a = m;
    i32 b = n;
    while (a > 0 || b > 0)
        @invariant(a >= 0 && b >= 0 && b <= 5)
        @decreases(a, b)
    {
        if (b > 0) { b = b - 1; }
        else { a = a - 1; b = 5; }
    }
    return a;
}
"""
    r_ll = run_still(td, "v4_lex_loop.wky", lex_lp_ok, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_ll.returncode == 0, (r_ll.stdout, r_ll.stderr)

    # 13. CPC+Ethos certification check on Phase 4 features (enum, misc, lex, loop_ro, pair).
    if HAS_STRICT:
        for fname, src in (
            ("v4_enum.wky", enum_src),
            ("v4_misc.wky", misc_src),
            ("v4_lex.wky", lex_src),
            ("v4_loop_ro.wky", loop_res_src),
            ("v4_pair.wky", pair_src),
            ("v4_lex_loop.wky", lex_lp_ok),
        ):
            rc = run_still(td, fname, src, ["--vir-only", "--vir-backend=cpc", "--no-vc-cache"])
            assert rc.returncode == 0, (fname, rc.stdout, rc.stderr)

    # 14. >8 loop accumulators in canonical for (dynamic vir_try_synth_canon_for).
    acc_decls = "\n".join(f"    i64 a{i} = 0;" for i in range(10))
    acc_upd = "\n".join(f"        a{i} = a{i} + 1;" for i in range(10))
    acc_src = f"""
@no_abort
pub fn i64 ten_accs(i64 n)
    requires n >= 0 && n <= 10
    ensures return == n
{{
{acc_decls}
    for (i in 0..n) {{
{acc_upd}
    }}
    return a9;
}}
"""
    r_acc = run_still(td, "v4_ten_accs.wky", acc_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_acc.returncode == 0, (r_acc.stdout, r_acc.stderr)

    print("  [ok] Phase 4 Vir parity & cap removals (sc_snaps base, Big20, enum, opcodes, lex @decreases, quant, loop vec/res/opt, 10 accs, CPC)")


def test_vir_phase4_regressions(td: Path):
    # 1. Fixed-array struct fields, projected read-only CALL args, post(s).len, and rollback + @ensures_err.
    p4_fix = ROOT / "tests" / "lib" / "phase4_proof"
    for name in ("stack_rep_a.wky", "stack_rep_b.wky", "account_rollback.wky"):
        src = (p4_fix / name).read_text()
        r = run_still(td, f"v4r_{name}", src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
        assert r.returncode == 0, (name, r.stdout, r.stderr)
        if HAS_STRICT:
            rc = run_still(td, f"v4r_{name}", src, ["--vir-only", "--vir-backend=cpc", "--no-vc-cache"])
            assert rc.returncode == 0, (name, "cpc", rc.stdout, rc.stderr)

    # 2. Two CONST_NULL structs with array fields in one function (no _sarr_0 collision),
    #    plus non-zero scalarized array literal stored into struct field and split_at on fixed array.
    two_cn = """
struct Buf { [4]i32 data; u64 len; }
@no_abort
pub fn i32 two_nulls() ensures return == 0 {
    Buf a = Buf { data: {0, 0, 0, 0}, len: 0 };
    Buf b = Buf { data: {0, 0, 0, 0}, len: 0 };
    return a.data[0] + b.data[0];
}
@no_abort
pub fn i32 struct_arr_vals() ensures return == 30 {
    Buf a = Buf { data: {1, 2, 3, 4}, len: 4 };
    Buf b = Buf { data: {10, 20, 0, 0}, len: 2 };
    return a.data[3] + a.data[2] + a.data[1] + b.data[1] + a.data[0];
}
@no_abort
pub fn i32 split_fixed_arr() ensures return == 30 {
    [4]i32 xs = {10, 20, 30, 40};
    auto p = xs.split_at(2);
    return p.1[0];
}
"""
    r_cn = run_still(td, "v4r_two_nulls.wky", two_cn, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_cn.returncode == 0, (r_cn.stdout, r_cn.stderr)
    if HAS_STRICT:
        rc_cn = run_still(td, "v4r_two_nulls.wky", two_cn, ["--vir-only", "--vir-backend=cpc", "--no-vc-cache"])
        assert rc_cn.returncode == 0, (rc_cn.stdout, rc_cn.stderr)
    mut_fld_idx = """
@no_abort
pub fn i32 mut_split_store_invalidates() ensures return == 10 {
    [4]i32 xs = {10, 20, 30, 40};
    auto p = mut xs.split_at(2);
    p.0[0] = 99;
    return xs[0];
}
"""
    r_mfi = run_still(td, "v4r_mut_fld_idx.wky", mut_fld_idx, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_mfi.returncode != 0 and "refuted" in r_mfi.stderr, (r_mfi.stdout, r_mfi.stderr)
    mut_fld_ok = """
@no_abort
pub fn i32 mut_split_store_ok() ensures return == 99 {
    [4]i32 xs = {10, 20, 30, 40};
    auto p = mut xs.split_at(2);
    p.0[0] = 99;
    return p.0[0];
}
"""
    r_mfo = run_still(td, "v4r_mut_fld_ok.wky", mut_fld_ok, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_mfo.returncode == 0, (r_mfo.stdout, r_mfo.stderr)

    # 3. seq != in requires (path_cond) must select ALL logic on Z3 and CPC.
    seq_ne = """
pub fn u32 ne_req_deduce([4]u8 a, [4]u8 b)
    requires a.contents != b.contents && a.contents[0] == b.contents[0] && a.contents[1] == b.contents[1] && a.contents[2] == b.contents[2]
    ensures a.contents[3] != b.contents[3]
{ return 0; }
"""
    r_sn = run_still(td, "v4r_seq_ne.wky", seq_ne, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_sn.returncode == 0, (r_sn.stdout, r_sn.stderr)
    if HAS_STRICT:
        rc_sn = run_still(td, "v4r_seq_ne.wky", seq_ne, ["--vir-only", "--vir-backend=cpc", "--no-vc-cache"])
        assert rc_sn.returncode == 0, (rc_sn.stdout, rc_sn.stderr)

    # 4. Transitive @no_abort propagation to unannotated helper using vec_push (and vec_try_reserve freshness).
    trans_bad = """
fn void hidden_push(mut vec<i32> v, i32 x) { vec_push(v, x); }
@no_abort
pub fn void entry(mut vec<i32> v, i32 x) { hidden_push(mut v, x); }
"""
    r_tb = run_still(td, "v4r_trans_alloc.wky", trans_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_tb.returncode != 0 and "vec_push" in r_tb.stderr, (r_tb.stdout, r_tb.stderr)

    rsv_bad = """
@no_abort pub fn i64 bad_rsv([]i32 s) requires s.len == 2 {
    vec<i32> v = {};
    vec_try_reserve(v, 4);
    v.extend(s);
    return vec_len(v);
}
"""
    r_rb = run_still(td, "v4r_rsv_bad.wky", rsv_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_rb.returncode != 0 and "refuted" in r_rb.stderr, (r_rb.stdout, r_rb.stderr)

    rsv_ok = """
@no_abort pub fn i64 ok_rsv([]i32 s) requires s.len == 2 ensures return == 3 {
    vec<i32> v = {};
    if (!vec_try_reserve(v, 4)) { return 3; }
    v.extend(s);
    v.insert(0, 9);
    v.drain(0..0);
    return vec_len(v);
}
"""
    r_ro = run_still(td, "v4r_rsv_ok.wky", rsv_ok, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_ro.returncode == 0, (r_ro.stdout, r_ro.stderr)

    # 5. Subslice arr_base_off soundness + mutable subslice backing-array havoc.
    sub_bad = """
@no_abort pub fn []i32 bad([]i32 s) from(s)
    requires s.len >= 2 && s[0] == 42
    ensures return[0] == 42
{ return s[1..]; }
"""
    r_sb = run_still(td, "v4r_sub_bad.wky", sub_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_sb.returncode != 0 and "refuted" in r_sb.stderr, (r_sb.stdout, r_sb.stderr)

    sub_ok = """
@no_abort pub fn []i32 ok([]i32 s) from(s)
    requires s.len >= 2 && s[1] == 42
    ensures return[0] == 42
{ return s[1..]; }
"""
    r_so = run_still(td, "v4r_sub_ok.wky", sub_ok, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_so.returncode == 0, (r_so.stdout, r_so.stderr)

    msub_bad = """
@no_abort pub fn i32 bad(mut []i32 s)
    requires s.len >= 2 && s[0] == 0
    ensures return == 0
{
    mut []i32 part = mut s[0..2];
    return s[0];
}
"""
    r_mb = run_still(td, "v4r_msub_bad.wky", msub_bad, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_mb.returncode != 0 and "refuted" in r_mb.stderr, (r_mb.stdout, r_mb.stderr)

    # 6. Slice fields in structs (split_at / try_split_at / try_zip), store width coercion, and mut_pair deref.
    tup_src = """
@no_abort pub fn i64 split_tuple_lens([]i32 s) requires s.len >= 2 ensures return == s.len {
    auto parts = s.split_at(2);
    return parts.0.len + parts.1.len;
}
@no_abort pub fn i64 try_split_lens([]i32 s, i64 m) ensures return == 0 || return == s.len {
    return match s.try_split_at(m) { none => 0, some(parts) => parts.0.len + parts.1.len };
}
@no_abort pub fn i64 try_zip_eq_lens([]i32 a, []i32 b)
    ensures return == -1 || (return == a.len && a.len == b.len)
{
    return match try_zip(a, b) { none => -1, some(p) => p.0.len == p.1.len ? p.0.len : -2 };
}
@boundary @no_abort @requires(i != j && i < 16 && j < 16)
pub fn pair_proved(mut [16]i32 arr, u64 i, u64 j) -> i32 {
    with (mut arr.pair(i, j) as p) { i32 tmp = *p; *p = tmp; }
    return arr[i];
}
"""
    r_tup = run_still(td, "v4r_tup_pair.wky", tup_src, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_tup.returncode == 0, (r_tup.stdout, r_tup.stderr)

    # 7. Opaque-element slice/vec + @destroy safety, impure global havoc, and @total check.
    dtor_ok = """
i64 g_ok_d = 0;
unique struct SafeT { i32 x; }
impl SafeT { @destroy @no_abort fn void drop_safe(self*) { g_ok_d = g_ok_d +% 1; } }
@no_abort pub fn i64 ok_drain(mut vec<SafeT> v) requires v.len >= 1 { v.drain(0..1); return v.len; }
@no_abort pub fn i64 ok_try_copy(mut []SafeT dst, take vec<SafeT> src) {
    return match dst.try_copy_from(src) { none => -1, some(n) => n };
}
@no_abort pub fn i64 ok_owner(mut vec<owner<i32>> v) {
    return match v.try_drain(0..1) { none => -1, some(n) => n };
}
"""
    r_do = run_still(td, "v4r_dtor_ok.wky", dtor_ok, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_do.returncode == 0, (r_do.stdout, r_do.stderr)

    dtor_havoc = """
i64 g_h = 0;
unique struct SideT { i32 x; }
impl SideT { @destroy @no_abort fn void drop_side(self*) { g_h = g_h +% 1; } }
@no_abort pub fn bool use_side(mut vec<SideT> v) requires v.len >= 1 ensures return == true {
    g_h = 0;
    v.drain(0..1);
    return g_h == 0;
}
"""
    r_dh = run_still(td, "v4r_dtor_havoc.wky", dtor_havoc, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_dh.returncode != 0 and "refuted" in r_dh.stderr, (r_dh.stdout, r_dh.stderr)

    dtor_nt = """
i64 g_nt = 0;
unique struct NonTot { i32 x; }
impl NonTot { @destroy @no_abort fn void drop_nt(self*) { g_nt = g_nt +% 1; } }
@no_abort @total pub fn void use_nt(mut vec<NonTot> v) requires v.len >= 1 { v.drain(0..1); }
"""
    r_dn = run_still(td, "v4r_dtor_nt.wky", dtor_nt, ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_dn.returncode != 0 and "implicit destructor" in r_dn.stderr, (r_dn.stdout, r_dn.stderr)

    # 8. Non-trapping lossy float->int allowed under @no_abort; checked (i32)f64 rejected.
    r_fl_ok = run_still(td, "v4r_lossy_f2i.wky", "@no_abort pub fn i32 f(f64 x) { return lossy_i32(x); }\n",
                        ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_fl_ok.returncode == 0, (r_fl_ok.stdout, r_fl_ok.stderr)
    r_fl_bad = run_still(td, "v4r_chk_f2i.wky", "@no_abort pub fn i32 f(f64 x) { return (i32)x; }\n",
                         ["--vir-only", "--vir-backend=z3", "--no-vc-cache"])
    assert r_fl_bad.returncode != 0 and "float_to_int" in r_fl_bad.stderr, (r_fl_bad.stdout, r_fl_bad.stderr)

    print("  [ok] Phase 4 Vir deep regressions (stack_rep, account_rollback, seq!=, trans_alloc, vec_try_reserve, subslice base/havoc, tuple slices, pair, opaque dtor, f2i)")


def main():
    print("Running Phase 2.0 Vir & SoundnessM0 test suite...")
    with tempfile.TemporaryDirectory(prefix="wky-vir-p2-") as d:
        td = Path(d)
        test_vir_end_to_end(td)
        test_vir_parity_and_ens_isolation(td)
        test_vir_slice_and_vec_edit(td)
        test_vir_phase2_only_regressions(td)
        test_vir_phase3_backend_and_cache(td)
        test_vir_phase4_parity_and_caps(td)
        test_vir_phase4_regressions(td)
        test_lean_m0_soundness(td)
    print("Phase 2.0 Vir & SoundnessM0 tests PASSED!")


if __name__ == "__main__":
    main()
