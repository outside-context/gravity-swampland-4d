#!/usr/bin/env python3
"""
Independent, zero-dependency, Python 3 stdlib exact-rational verifier for 4D Einstein-Maxwell
positivity bounds (Henriksson-McPeak-Russo-Vichi arXiv:2203.08164, JHEP 08 (2022) 184):
  - EMGlobalWGC     (`certs/cert_em_globalwgc.json`     <-> `EMGlobalWGC.lean`)
  - EMMixedWGC      (`certs/cert_em_mixedwgc.json`      <-> `EMMixedWGC.lean`)
  - EMF2WCausality  (`certs/cert_em_f2wcausality.json`  <-> `EMF2WCausality.lean`)
  - UV-Completion Regression Suite (HMRV Table 3: Scalar, Axion, QED, sQED, W+/-, massive spin-2)
  - Exact-Fraction HMRV Table 2 Audit (sign-independent |B| > 0 obstruction, both +I_0 and -I_0
    conventions, exact moments, spin-2 and spin-4 threshold evaluations, and finite-spin checks)

ZERO external packages (strictly stdlib: json, math, fractions, os, re, sys).
ZERO bare `assert` statements (100% safe under `python3 -B -O verify.py`).
ZERO floating-point comparisons in any certification gate.
"""
import json
import math
import os
import re
import sys
from fractions import Fraction

BASE_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_DIR = os.path.join(BASE_DIR, "certs")
LEAN_DIR = os.path.join(BASE_DIR, "lean", "EftGrav4D")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"[VERIFY FAILED] {msg}")


def load_json_strict(path: str):
    """Strict JSON loader rejecting duplicate keys and nonstandard NaN/Infinity constants."""
    def _no_dups(pairs):
        obj = {}
        for k, v in pairs:
            check(k not in obj, f"JSON duplicate key {k!r} in {os.path.basename(path)}")
            obj[k] = v
        return obj
    def _no_const(tok):
        raise RuntimeError(f"[VERIFY FAILED] JSON nonstandard constant {tok!r} in {os.path.basename(path)}")
    with open(path, encoding="utf-8") as fp:
        return json.load(fp, object_pairs_hook=_no_dups, parse_constant=_no_const)


def icbrt(n: int) -> int:
    """Exact pure-integer floor cube root (zero floating-point operations)."""
    check(type(n) is int and n >= 0, f"icbrt: expected nonneg int, got {n!r}")
    if n < 2:
        return n
    lo, hi = 1, 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# ==============================================================================
# Strict Exact Rational / Integer Parsing & Comment-Stripped Lean Decl Parser
# ==============================================================================

def parse_int(val, ctx: str = "int") -> int:
    check(type(val) is int, f"{ctx}: expected exact int, got {type(val).__name__}")
    return val


def parse_pos_int(val, ctx: str = "pos_int") -> int:
    v = parse_int(val, ctx)
    check(v > 0, f"{ctx}: expected > 0, got {v}")
    return v


def parse_nonneg_int(val, ctx: str = "nonneg_int") -> int:
    v = parse_int(val, ctx)
    check(v >= 0, f"{ctx}: expected >= 0, got {v}")
    return v


def parse_rat(pair, ctx: str = "rat") -> Fraction:
    check(isinstance(pair, list) and len(pair) == 2, f"{ctx}: expected [num, den] list")
    num = parse_int(pair[0], f"{ctx}.num")
    den = parse_pos_int(pair[1], f"{ctx}.den")
    return Fraction(num, den)


# Alias kept for external callers (strictly validated)
def fr(pair, ctx: str = "rat") -> Fraction:
    return parse_rat(pair, ctx)


def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def parse_lean_decls(src: str) -> dict:
    clean = strip_lean_comments(src)
    check(not re.search(r"\b(sorry|admit|native_decide)\b", clean), "Forbidden token in Lean source")
    decls = {}
    pat = re.compile(r"^(def|theorem|structure)\s+([A-Za-z0-9_']+)", re.M)
    matches = list(pat.finditer(clean))
    for idx, m in enumerate(matches):
        kind, name = m.group(1), m.group(2)
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        body = clean[start:end].strip()
        check(name not in decls, f"LeanSync: duplicate declaration {name}")
        decls[name] = (kind, body)
    return decls


def norm_ws(s: str) -> str:
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\[\s+", "[", s)
    s = re.sub(r"\s+\]", "]", s)
    s = re.sub(r"\s+,", ",", s)
    return s


def _q_lit(q: Fraction) -> str:
    return f"⟨{q.numerator}, {q.denominator}⟩"


def _int_list_lit(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _poly2_lit(mat) -> str:
    return "[" + ", ".join(_int_list_lit(r) for r in mat) + "]"


def require_def_eq(decls: dict, name: str, expected_rhs: str, label: str) -> None:
    check(name in decls and decls[name][0] == "def", f"LeanSync: missing active `def {name}` in {label}")
    body = decls[name][1]
    check(":=" in body, f"LeanSync: malformed `def {name}` in {label}")
    rhs = norm_ws(body.split(":=", 1)[1])
    rhs = re.sub(r"\s*end\s+EftGrav4D\s*$", "", rhs)
    check(
        rhs == norm_ws(expected_rhs),
        f"LeanSync: `{label}.{name}` RHS mismatch (got `{rhs[:72]}...`, expected `{norm_ws(expected_rhs)[:72]}...`)",
    )


def require_decl_contains(decls: dict, kind: str, name: str, needle: str, label: str) -> None:
    check(name in decls and decls[name][0] == kind, f"LeanSync: missing active `{kind} {name}` in {label}")
    body = norm_ws(decls[name][1])
    n_ws = norm_ws(needle)
    pat = r"(?<!\d)" + re.escape(n_ws) + r"(?!\d)"
    check(re.search(pat, body) is not None, f"LeanSync: `{label}.{name}` ({kind}) missing expected literal `{needle}`")


# ==============================================================================
# Exact Rational Brackets for pi (Machin's Formula) and ln(2) (Zero Floats!)
# ==============================================================================

def atan_unit_bracket(den: int, pairs: int = 10):
    """Exact alternating-series bracket for arctan(1/den) in pure Fraction arithmetic."""
    s = Fraction(0)
    x = Fraction(1, den)
    x2 = x * x
    xp = x
    for k in range(2 * pairs):
        if k % 2 == 0:
            s += xp / Fraction(2 * k + 1)
        else:
            s -= xp / Fraction(2 * k + 1)
        xp *= x2
    return s, s + xp / Fraction(4 * pairs + 1)


def exact_machin_pi_bracket():
    """Exact rational bracket pi_lo < pi < pi_hi from pi/4 = 4*atan(1/5) - atan(1/239)."""
    a5_lo, a5_hi = atan_unit_bracket(5, 10)
    a239_lo, a239_hi = atan_unit_bracket(239, 6)
    return Fraction(16) * a5_lo - Fraction(4) * a239_hi, Fraction(16) * a5_hi - Fraction(4) * a239_lo


def exact_ln2_bracket(terms: int = 16):
    """Exact rational bracket ln2_lo < ln(2) < ln2_hi from ln(2) = 2 * sum 1/((2k+1) 3^(2k+1))."""
    s = Fraction(0)
    p3 = 3
    for k in range(terms):
        s += Fraction(2, (2 * k + 1) * p3)
        p3 *= 9
    rem = Fraction(2, (2 * terms + 1) * p3) * Fraction(9, 8)
    return s, s + rem


# ==============================================================================
# Exact 1D & 2D Polynomial / Bernstein / Bivariate Rational-Function Arithmetic
# ==============================================================================

def pascal_row(n: int):
    r = [1]
    for _ in range(n):
        r = [r[0]] + [r[i] + r[i + 1] for i in range(len(r) - 1)] + [r[-1]]
    return r


def elevate1d(bs):
    return [bs[0]] + [bs[i] + bs[i + 1] for i in range(len(bs) - 1)] + [bs[-1]]


def to_scaled_bernstein_1d(p):
    if not p:
        return [0]
    if len(p) == 1:
        return [p[0]]
    bs = to_scaled_bernstein_1d(p[1:])
    pr = pascal_row(len(p) - 1)
    c = p[0]
    return [c * pr[0]] + [c * pr[i] + bs[i - 1] for i in range(1, len(p))]


def min_bernstein_1d(p_int, extra: int) -> Fraction:
    """Return exact minimum Bernstein coefficient of p_int on [0, 1] after `extra` elevations."""
    bs = to_scaled_bernstein_1d(p_int)
    for _ in range(extra):
        bs = elevate1d(bs)
    deg = len(bs) - 1
    pr = pascal_row(deg)
    return min(Fraction(bs[i], pr[i]) for i in range(deg + 1))


def check_sb_1d(p_int, extra: int) -> bool:
    return min_bernstein_1d(p_int, extra) >= 0


def min_bernstein_2d(A, dy: int):
    """Return exact minimum 2D Bernstein coefficient on [0, 1]^2, or None if degree > dy."""
    target_len = dy + 1
    B1 = []
    for r in A:
        sb = to_scaled_bernstein_1d(r)
        if len(sb) > target_len:
            return None
        while len(sb) < target_len:
            sb = elevate1d(sb)
        B1.append(sb)
    dx = len(A) - 1
    pr_x = pascal_row(dx)
    pr_y = pascal_row(dy)
    mn = None
    for q in range(target_len):
        col = [row[q] for row in B1]
        sb_col = to_scaled_bernstein_1d(col)
        for i, val in enumerate(sb_col):
            v = Fraction(val, pr_x[i] * pr_y[q])
            mn = v if mn is None else min(mn, v)
    return mn


def check_sb_2d(A, dy: int) -> bool:
    mn = min_bernstein_2d(A, dy)
    return mn is not None and mn >= 0


def poly1_mul_frac(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly1_add_frac(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i, v in enumerate(p):
        res[i] += v
    for i, v in enumerate(q):
        res[i] += v
    return res


def poly1_shift_scale_exact(coeffs_frac, a_frac, b_frac):
    d = len(coeffs_frac) - 1
    h = b_frac - a_frac
    res = [Fraction(0)]
    for c in reversed(coeffs_frac):
        new_res = [Fraction(0)] * (len(res) + 1)
        for i, v in enumerate(res):
            new_res[i] += v * a_frac
            new_res[i + 1] += v * h
        new_res[0] += c
        res = new_res
    return res[: d + 1]


def poly2_shift_scale_exact(mat_frac, ax, bx, ay, by):
    dx = len(mat_frac) - 1
    dy = max(len(r) for r in mat_frac) - 1
    mat_y = [poly1_shift_scale_exact(r + [Fraction(0)] * (dy + 1 - len(r)), ay, by) for r in mat_frac]
    out = [[Fraction(0)] * (dy + 1) for _ in range(dx + 1)]
    for j in range(dy + 1):
        col = [mat_y[i][j] for i in range(dx + 1)]
        tcol = poly1_shift_scale_exact(col, ax, bx)
        for i in range(dx + 1):
            out[i][j] = tcol[i]
    return out


def exact_poly_box_abs_max(mat_frac, u0: Fraction, u1: Fraction, t0: Fraction, t1: Fraction) -> Fraction:
    sub = poly2_shift_scale_exact(mat_frac, u0, u1, t0, t1)
    dx = len(sub) - 1
    dy = len(sub[0]) - 1

    def to_sb_frac(row):
        if len(row) == 1:
            return [row[0]]
        bs = to_sb_frac(row[1:])
        pr = pascal_row(len(row) - 1)
        c = row[0]
        return [c * pr[0]] + [c * pr[i] + bs[i - 1] for i in range(1, len(row))]

    B1 = [to_sb_frac(r) for r in sub]
    pr_x = pascal_row(dx)
    pr_y = pascal_row(dy)
    mx = Fraction(0)
    for q in range(dy + 1):
        col = [B1[i][q] for i in range(dx + 1)]
        sb_col = to_sb_frac(col)
        for i, val in enumerate(sb_col):
            av = abs(val) / Fraction(pr_x[i] * pr_y[q])
            if av > mx:
                mx = av
    return mx


# Sparse bivariate polynomial arithmetic in (u, t) for exact SL adjoint reconstruction
def _b_add(A: dict, B: dict, sgn: int = 1) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) + sgn * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _b_mul(A: dict, B: dict) -> dict:
    out = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def _b_du(A: dict) -> dict:
    return {(i - 1, j): v * Fraction(i) for (i, j), v in A.items() if i > 0}


def _b_div_u(A: dict) -> dict:
    out = {}
    for (i, j), v in A.items():
        check(i >= 1, f"Bivariate polynomial not divisible by u at {(i, j)}")
        out[(i - 1, j)] = v
    return out


def _b_mul_u(A: dict) -> dict:
    return {(i + 1, j): v for (i, j), v in A.items()}


def _b_to_mat(A: dict):
    du = max((i for i, _ in A), default=0)
    dt = max((j for _, j in A), default=0)
    M = [[Fraction(0)] * (dt + 1) for _ in range(du + 1)]
    for (i, j), v in A.items():
        M[i][j] = v
    return M


def _sl_rat_div(P: dict, m: int, beta: int, R2: Fraction):
    """Exact formal Jacobi SL adjoint D_beta^*(P / Q^m) = num / Q^(m+1) for m >= 1."""
    Q = {(0, 0): Fraction(1), (2, 1): -R2}
    Qp = {(1, 1): Fraction(-2) * R2}
    H = _b_div_u(P)
    Hp = _b_du(H)
    term1 = _b_mul_u(_b_add(_b_mul(Hp, Q), _b_mul(H, Qp), sgn=-m))
    G = _b_add(term1, _b_mul({(1, 1): Fraction(2 * beta) * R2}, P)) if beta != 0 else term1
    Gp = _b_du(G)
    num = _b_add(_b_mul(Gp, Q), _b_mul(G, Qp), sgn=-m)
    return {k: -v for k, v in num.items()}, m + 1


def _sl_poly(P: dict, beta: int, R2: Fraction) -> dict:
    """Exact formal Jacobi SL adjoint D_beta^*(P) for polynomial P (m = 0)."""
    Q = {(0, 0): Fraction(1), (2, 1): -R2}
    H = _b_div_u(P)
    Hp = _b_du(H)
    G = _b_mul_u(_b_mul(Hp, Q))
    if beta != 0:
        G = _b_add(G, _b_mul({(1, 1): Fraction(2 * beta) * R2}, P))
    return {k: -v for k, v in _b_du(G).items()}


def _fourth_root_lo(x: Fraction, den: int = 1000) -> Fraction:
    """Exact integer floor of x^(1/4) at resolution 1/den (ZERO floats!)."""
    check(x > 0, "fourth_root_lo requires x > 0")
    rhs = (x.numerator * (den ** 4)) // x.denominator
    q_num = math.isqrt(math.isqrt(rhs))
    while (q_num + 1) ** 4 * x.denominator <= x.numerator * (den ** 4):
        q_num += 1
    while q_num ** 4 * x.denominator > x.numerator * (den ** 4):
        q_num -= 1
    return Fraction(q_num, den)


def _b0_pow32_lo(b0_int: int) -> Fraction:
    r = math.isqrt((b0_int ** 3) * (10 ** 6))
    while Fraction(r, 1000) ** 2 > Fraction(b0_int ** 3):
        r -= 1
    return Fraction(r, 1000)


def exact_legendre_coeffs(J: int):
    coeffs = []
    num, den = 1, 1
    for k in range(J + 1):
        if k > 0:
            num *= -(J - k + 1) * (J + k)
            den *= k * k
        coeffs.append(Fraction(num, den))
    return coeffs


def exact_jacobi4_coeffs(J: int):
    return [Fraction((-1) ** k * math.comb(J - 2, k) * math.comb(J + 2 + k, k), 1) for k in range(J - 1)]


def div_by_1_minus_z(poly):
    if all(v == 0 for v in poly):
        return [Fraction(0)]
    q = [Fraction(0)] * (len(poly) - 1)
    acc = Fraction(0)
    for k in range(len(poly) - 1):
        acc += poly[k]
        q[k] = acc
    check(acc + poly[-1] == 0, "Polynomial not divisible by (1 - z)")
    return q


def verify_1d_cert_against_exact_poly(poly_exact, certs, label: str) -> Fraction:
    """Verify exact 1D piecewise integer-scaled Bernstein lower bound; returns exact min margin."""
    check(isinstance(certs, list) and len(certs) > 0, f"{label}: empty interval cert")
    check(parse_rat(certs[0]["a"], f"{label}[0].a") == Fraction(0), f"{label}: first a != 0")
    prev_b = Fraction(0)
    min_margin = None
    for idx, c in enumerate(certs):
        a = parse_rat(c["a"], f"{label}[{idx}].a")
        b = parse_rat(c["b"], f"{label}[{idx}].b")
        sc = parse_pos_int(c["scale"], f"{label}[{idx}].scale")
        ex = parse_nonneg_int(c["extra"], f"{label}[{idx}].extra")
        check(isinstance(c["poly"], list) and len(c["poly"]) > 0, f"{label}[{idx}].poly empty")
        p_int = [parse_int(x, f"{label}[{idx}].poly[{k}]") for k, x in enumerate(c["poly"])]
        check(a == prev_b and a < b, f"{label} int {idx}: non-contiguous [{a}, {b}]")
        prev_b = b
        sub_exact = poly1_shift_scale_exact(poly_exact, a, b)
        check(len(p_int) >= len(sub_exact), f"{label} int {idx}: degree mismatch")
        for k, v in enumerate(sub_exact):
            check(Fraction(p_int[k], sc) <= v, f"{label} int {idx} coeff {k}: integer floor exceeds exact rational!")
        for k in range(len(sub_exact), len(p_int)):
            check(p_int[k] <= 0, f"{label} int {idx} extra coeff {k} > 0")
        mb = min_bernstein_1d(p_int, ex)
        check(mb >= 0, f"{label} int {idx}: 1D Bernstein FAILED!")
        margin = mb / Fraction(sc)
        min_margin = margin if min_margin is None else min(min_margin, margin)
    check(prev_b == Fraction(1), f"{label}: last b != 1")
    return min_margin


# ==============================================================================
# 4D Einstein-Maxwell Certificates (beta-independent F^4, Mixed F^4-F^2W, F^2W)
# ==============================================================================

def verify_em_certificate(json_name: str, lean_name: str, pfx: str, step_label: str, expected_mode: str = None) -> dict:
    print(f"\n[{step_label}] Verifying {lean_name} ({json_name})...")
    jpath = os.path.join(CERT_DIR, json_name)
    cert = load_json_strict(jpath)

    mode = cert["mode"]
    expected_map = {"EMGlobalWGC": "g2_global", "EMMixedWGC": "g2_beta0", "EMF2WCausality": "beta2_ray"}
    exp_m = expected_mode if expected_mode is not None else expected_map.get(lean_name)
    if exp_m is not None:
        check(mode == exp_m, f"{lean_name}: expected mode {exp_m!r}, got {mode!r}")
    R = parse_rat(cert["R"], f"{lean_name}.R")
    R2 = R * R
    t_split = parse_rat(cert["t_split"], f"{lean_name}.t_split")
    J0 = parse_pos_int(cert["J0"], f"{lean_name}.J0")
    Lam_fwd = parse_rat(cert["Lam_fwd"], f"{lean_name}.Lam_fwd")
    g1_floor = parse_rat(cert["g1_floor"], f"{lean_name}.g1_floor")
    check(Lam_fwd >= Fraction(0) and g1_floor > Fraction(0), f"{lean_name}: expected Lam_fwd >= 0 and g1_floor > 0")
    phi1_u = [parse_rat(x, f"{lean_name}.phi1_u[{i}]") for i, x in enumerate(cert["phi1_u"])]
    phi0_u = [parse_rat(x, f"{lean_name}.phi0_u[{i}]") for i, x in enumerate(cert["phi0_u"])]

    check(R == Fraction(19, 20), f"{lean_name}: unexpected R={R}")
    check(t_split == Fraction(1, 5), f"{lean_name}: unexpected t_split={t_split}")
    check(J0 >= 48, f"{lean_name}: J0={J0} < 48 (beta=4 bump threshold)")
    check(R2 * t_split < Fraction(100, 441), f"{lean_name}: tau_split >= (10/21)^2")
    check(phi1_u[0] == 0 and phi0_u[0] == 0, f"{lean_name}: phi(0) != 0")
    # Verify order-4 vanishing at u = 1 so W_1(1) = W_1'(1) = 0 identically (zero IBP boundary terms)
    for name_p, p_u in [("phi1_u", phi1_u), ("phi0_u", phi0_u)]:
        for d_ord in range(4):
            val_at_1 = sum(c * math.perm(k, d_ord) for k, c in enumerate(p_u) if k >= d_ord)
            check(val_at_1 == Fraction(0), f"{lean_name}: {name_p}^({d_ord})(1) != 0 (IBP boundary condition)")

    def mom1(pow_u: int) -> Fraction:
        return sum(c / Fraction(k + pow_u + 1) for k, c in enumerate(phi1_u))

    def mom0(pow_u: int) -> Fraction:
        return sum(c / Fraction(k + pow_u + 1) for k, c in enumerate(phi0_u))

    def int_abs_pow(poly_u, p_pow: int) -> Fraction:
        tot = Fraction(0)
        for j in range(16):
            a_j, b_j = Fraction(j, 16), Fraction(j + 1, 16)
            sh = poly1_shift_scale_exact(poly_u, (a_j + b_j) / 2, b_j)
            tot += sum(abs(c) for c in sh) * (b_j ** (p_pow + 1) - a_j ** (p_pow + 1)) / Fraction(p_pow + 1)
        return tot

    # 1. Exact low-energy & simultaneous O(t) + O(l^2 t^2) cancellation moments
    L1_1 = R * mom1(0)
    L1_4p2 = Fraction(4) * (R ** 3) * mom1(2)
    mom_ot = (R ** 3) * (mom1(2) + mom0(2))
    mom_l2t2 = (R ** 5) * mom0(4)
    A_exact = phi1_u[1] / R
    B_R_exact = -sum(phi1_u[k] / Fraction((k - 1) * R) for k in range(2, len(phi1_u)))
    ln_19_20_ub = Fraction(-1231, 24000)
    B_M_exact = B_R_exact - A_exact * ln_19_20_ub

    check(L1_1 == parse_rat(cert["L1_1"], f"{lean_name}.L1_1"), f"{lean_name}: L1_1 mismatch")
    check(L1_4p2 == parse_rat(cert["L1_4p2"], f"{lean_name}.L1_4p2"), f"{lean_name}: L1_4p2 mismatch")
    check(mom_ot == Fraction(0), f"{lean_name}: O(t) moment int(phi1+phi0)p^2 != 0: {mom_ot}")
    check(mom_l2t2 == Fraction(0), f"{lean_name}: O(l^2 t^2) moment int(phi0)p^4 != 0: {mom_l2t2}")
    check(A_exact == parse_rat(cert["A_exact"], f"{lean_name}.A_exact"), f"{lean_name}: A_exact mismatch")
    check(B_M_exact == parse_rat(cert["B_M_exact"], f"{lean_name}.B_M_exact"), f"{lean_name}: B_M_exact mismatch")

    if mode == "g2_global":
        check(L1_1 == Fraction(1) and L1_4p2 == Fraction(0), f"{lean_name}: expected L1[1]=1, L1[4p^2]=0")
    elif mode == "g2_beta0":
        check(L1_1 == Fraction(1) and Fraction(0) < L1_4p2 < Fraction(2, 3), f"{lean_name}: kappa out of (0, 2/3)")
    elif mode == "beta2_ray":
        check(L1_1 == Fraction(1, 3) and L1_4p2 == Fraction(-1), f"{lean_name}: expected L1[1]=1/3, L1[4p^2]=-1")
    else:
        raise RuntimeError(f"[VERIFY FAILED] {lean_name}: unknown mode {mode!r}")

    # Exact pole cut-out constant C_pole_int for 0 < eps <= 1/20
    eps_cap = Fraction(1, 20)
    C_pole_exact = sum(abs(phi1_u[k]) * ((eps_cap / R) ** (k - 2)) / Fraction(k - 1) for k in range(2, len(phi1_u))) / R2
    C_pole_int = parse_pos_int(cert["C_pole_int"], f"{lean_name}.C_pole_int")
    check(C_pole_exact <= Fraction(C_pole_int), f"{lean_name}: C_pole_exact > C_pole_int")

    # 2. Forward floor polynomials G11, G21, fwd1, fwd2 on t in [0, 1]
    N_g = 24
    G11_poly = [(R ** (7 + 2 * k)) * mom0(6 + 2 * k) for k in range(N_g)]
    rem_G11 = (R ** (7 + 2 * N_g)) * int_abs_pow(phi0_u, 6 + 2 * N_g) / (Fraction(1) - R2)
    G11_lo = list(G11_poly); G11_lo[0] -= rem_G11
    G11_chk = list(G11_lo); G11_chk[0] -= g1_floor
    verify_1d_cert_against_exact_poly(G11_chk, cert["fwd_certs"]["G11"], f"{lean_name} G11")

    G21_poly = [((-1) ** k) * (R ** (7 + 2 * k)) * mom0(6 + 2 * k) for k in range(N_g)]
    rem_G21 = (R ** (7 + 2 * N_g)) * int_abs_pow(phi0_u, 6 + 2 * N_g)
    G21_lo = list(G21_poly); G21_lo[0] -= rem_G21
    G21_chk = list(G21_lo); G21_chk[0] -= g1_floor
    verify_1d_cert_against_exact_poly(G21_chk, cert["fwd_certs"]["G21"], f"{lean_name} G21")

    G10_poly = [(R ** (5 + 2 * k)) * (-mom1(4 + 2 * k) - Fraction(k + 2) * mom0(4 + 2 * k)) for k in range(N_g)]
    rem_G10 = (R ** (5 + 2 * N_g)) * (int_abs_pow(phi1_u, 4 + 2 * N_g) / (Fraction(1) - R2) + Fraction(N_g + 2) * int_abs_pow(phi0_u, 4 + 2 * N_g) / ((Fraction(1) - R2) ** 2))
    G10_lo = list(G10_poly); G10_lo[0] -= rem_G10
    verify_1d_cert_against_exact_poly(poly1_add_frac([Lam_fwd * c for c in G11_lo], G10_lo), cert["fwd_certs"]["fwd1"], f"{lean_name} fwd1")

    G20_poly = [((-1) ** k) * (R ** (5 + 2 * k)) * (-mom1(4 + 2 * k) + Fraction(6) * mom0(4 + 2 * k)) for k in range(N_g)]
    rem_G20 = (R ** (5 + 2 * N_g)) * (int_abs_pow(phi1_u, 4 + 2 * N_g) + Fraction(6) * int_abs_pow(phi0_u, 4 + 2 * N_g))
    G20_lo = list(G20_poly); G20_lo[0] -= rem_G20
    verify_1d_cert_against_exact_poly(poly1_add_frac([Lam_fwd * c for c in G21_lo], G20_lo), cert["fwd_certs"]["fwd2"], f"{lean_name} fwd2")

    # 3. Region I (EXACT polynomials for every spin in Ch1 and Ch2 + strict positive lower margin d_reg1!)
    ch1_spins = list(range(0, J0, 2))
    check(sorted(int(k) for k in cert["reg1"]["ch1"].keys()) == ch1_spins, f"{lean_name}: RegI Ch1 missing spins")
    d_reg1 = None
    for l in ch1_spins:
        Pl = exact_legendre_coeffs(l)
        lam = Fraction(l * (l + 1))
        num_g1 = list(Pl)
        if len(num_g1) < 2:
            num_g1 += [Fraction(0)] * (2 - len(num_g1))
        num_g1[1] -= Fraction(1)
        poly_g1 = div_by_1_minus_z(num_g1)
        one_m_Pl = [-c for c in Pl]; one_m_Pl[0] += Fraction(1)
        q1 = div_by_1_minus_z(one_m_Pl)
        inner = [-c for c in q1]
        if len(inner) < 2:
            inner += [Fraction(0)] * (2 - len(inner))
        inner[1] += lam
        poly_01 = [Fraction(0)] + div_by_1_minus_z(inner)
        deg_t = max(len(poly_g1), len(poly_01))
        P_t = [Fraction(0)] * deg_t
        for k, c in enumerate(poly_g1):
            P_t[k] += R * c * mom1(2 * k) * (R2 ** k)
        for k, c in enumerate(poly_01):
            P_t[k] += R * c * mom0(2 * k) * (R2 ** k)
        m1 = verify_1d_cert_against_exact_poly(P_t, cert["reg1"]["ch1"][str(l)], f"{lean_name} RegI Ch1 l={l}")
        d_reg1 = m1 if d_reg1 is None else min(d_reg1, m1)

    N_enc = 18
    two_p_tau = [Fraction(1)]
    for _ in range(N_enc + 1):
        two_p_tau = poly1_mul_frac(two_p_tau, [Fraction(2), Fraction(1)])
    m1_1m2u2, m0_1m2u2 = [], []
    pow_p = [Fraction(1)]
    for k in range(N_enc + 1):
        m1_1m2u2.append(sum(c * mom1(2 * j) for j, c in enumerate(pow_p)))
        m0_1m2u2.append(sum(c * mom0(2 * j) for j, c in enumerate(pow_p)))
        pow_p = poly1_mul_frac(pow_p, [Fraction(1), Fraction(-2)])
    int_abs_phi1 = int_abs_pow(phi1_u, 0)
    int_abs_phi0 = int_abs_pow(phi0_u, 0)
    ch2_den_max = (Fraction(2) + R2) ** (N_enc + 1)

    ch2_spins = list(range(2, J0))
    check(sorted(int(k) for k in cert["reg1"]["ch2"].keys()) == ch2_spins, f"{lean_name}: RegI Ch2 missing spins")
    for l in ch2_spins:
        Jl = exact_jacobi4_coeffs(l)
        lam = Fraction(l * (l + 1))
        P_tau = [Fraction(0)] * (len(Jl) + 2)
        for k, c in enumerate(Jl):
            P_tau[k] += R * c * mom1(2 * k)
            P_tau[k + 1] -= R * c * mom0(2 * k + 2)
        P_tau[0] += R * (mom1(0) + (lam - Fraction(6)) * mom0(0))
        P_tau[1] += R * (Fraction(7) - lam) * mom0(2)
        P_tot = poly1_mul_frac(two_p_tau, P_tau)
        c_rat0 = Fraction(6) - lam
        for k in range(N_enc + 1):
            mk = -m1_1m2u2[k] + c_rat0 * m0_1m2u2[k]
            fac = [Fraction(1)]
            for _ in range(N_enc - k):
                fac = poly1_mul_frac(fac, [Fraction(2), Fraction(1)])
            P_tot = poly1_add_frac(P_tot, [Fraction(0)] * k + [(Fraction(2) * R * mk) * v for v in fac])
        if len(P_tot) <= N_enc + 1:
            P_tot += [Fraction(0)] * (N_enc + 2 - len(P_tot))
        P_tot[N_enc + 1] -= R * (int_abs_phi1 + abs(c_rat0) * int_abs_phi0)
        P_t = [v * (R2 ** k) for k, v in enumerate(P_tot)]
        m2 = verify_1d_cert_against_exact_poly(P_t, cert["reg1"]["ch2"][str(l)], f"{lean_name} RegI Ch2 l={l}") / ch2_den_max
        d_reg1 = m2 if d_reg1 is None else min(d_reg1, m2)
    check(d_reg1 is not None and d_reg1 > 0, f"{lean_name}: Region I strict positive margin <= 0")

    # 4. INDEPENDENT Region IIa & IIb exact reconstruction from raw phi1_u, phi0_u (ZERO trusted JSON!)
    p1_b = {(k, 0): v for k, v in enumerate(phi1_u) if v != 0}
    p0_b = {(k, 0): v for k, v in enumerate(phi0_u) if v != 0}
    Q_b = {(0, 0): Fraction(1), (2, 1): -R2}
    Q2_b = _b_mul(Q_b, Q_b)
    Q3_b = _b_mul(Q2_b, Q_b)
    Q4_b = _b_mul(Q2_b, Q2_b)

    # Ch1 (beta=0): W_1 = R * (p1 * Q + R2 * t * u^2 * p0) / Q^2
    W1_num = _b_mul({(0, 0): R}, _b_add(_b_mul(p1_b, Q_b), _b_mul({(2, 1): R2}, p0_b)))
    W1_1_num, _ = _sl_rat_div(W1_num, 2, 0, R2)  # / Q^3
    w0 = W1_1_num.get((0, 0), Fraction(0))
    check(w0 > 0 and w0 == parse_rat(cert["w0"], f"{lean_name}.w0"), f"{lean_name}: w0 mismatch or <= 0")
    W1_1_sub = _b_add(W1_1_num, {k: v * w0 for k, v in Q3_b.items()}, sgn=-1)
    W2_1_num, _ = _sl_rat_div(W1_1_sub, 3, 0, R2)  # / Q^4
    mat_W1_1 = _b_to_mat(_b_mul(W1_1_num, Q_b))     # W1_1 * Q^4
    mat_W2_1 = _b_to_mat(_b_mul(W2_1_num, Q2_b))    # W2_1 * Q^6

    # Ch2 (beta=4): W_2 = R * (p1 - R2 * t * u^2 * p0)
    W2_in = _b_mul({(0, 0): R}, _b_add(p1_b, _b_mul({(2, 1): R2}, p0_b), sgn=-1))
    W1_2 = _sl_poly(W2_in, 4, R2)
    check(W1_2.get((0, 0), Fraction(0)) == w0, f"{lean_name}: W1_2(0) != w0")
    W2_2 = _sl_poly(_b_add(W1_2, {k: v * w0 for k, v in Q4_b.items()}, sgn=-1), 4, R2)
    # Verify W1_1_num(1, t) = W1_1_num'(1, t) = 0 and W1_2(1, t) = W1_2'(1, t) = 0 (C^1 continuity of R~_1 across u=1)
    for b_lbl, b_poly in [("W1_1_num", W1_1_num), ("W1_2", W1_2)]:
        t_pows = sorted({tj for (_, tj) in b_poly.keys()})
        for tj in t_pows:
            v0 = sum(v for (ui, tjj), v in b_poly.items() if tjj == tj)
            v1 = sum(Fraction(ui) * v for (ui, tjj), v in b_poly.items() if tjj == tj and ui >= 1)
            check(v0 == 0 and v1 == 0, f"{lean_name}: {b_lbl}(1, t^{tj}) or d_u != 0")
    mat_W1_2 = _b_to_mat(W1_2)
    mat_W2_2 = _b_to_mat(W2_2)

    lam0_J0 = Fraction(J0 * (J0 + 1))
    lam4_J0 = Fraction((J0 - 2) * (J0 + 3))
    r2a_ch1_rec, r2a_ch2_rec = Fraction(0), Fraction(0)
    nt_a, nu_a = 12, 24
    for i in range(nt_a):
        t0 = t_split + (Fraction(1) - t_split) * Fraction(i, nt_a)
        t1 = t_split + (Fraction(1) - t_split) * Fraction(i + 1, nt_a)
        s1, s2 = Fraction(0), Fraction(0)
        for j in range(nu_a):
            u0, u1 = Fraction(j, nu_a), Fraction(j + 1, nu_a)
            q_lo = Fraction(1) - R2 * t1 * u1 * u1
            s1 += Fraction(1, nu_a) * exact_poly_box_abs_max(mat_W1_1, u0, u1, t0, t1) / (q_lo ** 4)
            s2 += Fraction(1, nu_a) * exact_poly_box_abs_max(mat_W1_2, u0, u1, t0, t1) / (q_lo ** 2)
        fwd_lo = t0 * t0 * (lam0_J0 * t0 - Lam_fwd) * g1_floor
        check(fwd_lo > 0, f"{lean_name}: RegIIa fwd_lo <= 0")
        r2a_ch1_rec = max(r2a_ch1_rec, (s1 / (Fraction(4) * R2 * t0 * lam0_J0)) / fwd_lo)
        r2a_ch2_rec = max(r2a_ch2_rec, (s2 / (Fraction(4) * R2 * t0 * lam4_J0)) / fwd_lo)

    r2a_ch1 = parse_rat(cert["reg2"]["r2a_ch1"], f"{lean_name}.r2a_ch1")
    r2a_ch2 = parse_rat(cert["reg2"]["r2a_ch2"], f"{lean_name}.r2a_ch2")
    check(r2a_ch1 == r2a_ch1_rec and r2a_ch2 == r2a_ch2_rec, f"{lean_name}: RegIIa r2a mismatch vs derived!")
    check(r2a_ch1 < Fraction(1) and r2a_ch2 < Fraction(1), f"{lean_name}: RegIIa >= 1")
    fwd_lo_min = (t_split ** 2) * (lam0_J0 * t_split - Lam_fwd) * g1_floor
    d_reg2a = min(Fraction(1) - r2a_ch1, Fraction(1) - r2a_ch2) * fwd_lo_min
    check(d_reg2a > 0, f"{lean_name}: d_reg2a <= 0")

    nu_b, nt_b = 48, 8
    Imax_1_rec, Imax_2_rec = Fraction(0), Fraction(0)
    for i in range(nt_b):
        t0 = t_split * Fraction(i, nt_b)
        t1 = t_split * Fraction(i + 1, nt_b)
        s1, s2 = Fraction(0), Fraction(0)
        for j in range(nu_b):
            y0, y1 = Fraction(j, nu_b), Fraction(j + 1, nu_b)
            u0, u1 = y0 * y0, y1 * y1
            one_m_z = Fraction(1) - R2 * t1 * u1 * u1
            q_lo = _fourth_root_lo(one_m_z, 1000)
            s1 += Fraction(2, nu_b) * exact_poly_box_abs_max(mat_W2_1, u0, u1, t0, t1) / ((one_m_z ** 6) * q_lo)
            s2 += Fraction(2, nu_b) * exact_poly_box_abs_max(mat_W2_2, u0, u1, t0, t1) / ((one_m_z ** 2) * q_lo)
        Imax_1_rec = max(Imax_1_rec, s1 / w0)
        Imax_2_rec = max(Imax_2_rec, s2 / w0)
    check(Imax_1_rec == parse_rat(cert["reg2"]["Imax_1"], f"{lean_name}.Imax_1"), f"{lean_name}: Imax_1 mismatch")
    check(Imax_2_rec == parse_rat(cert["reg2"]["Imax_2"], f"{lean_name}.Imax_2"), f"{lean_name}: Imax_2 mismatch")

    fac0 = Fraction(1) - Fraction(1, (2 * J0 + 1) ** 2)
    fac4 = Fraction(1) - Fraction(25, (2 * J0 + 1) ** 2)
    tot_c1_rec = Fraction(41, 50) * (Fraction(21, 10) + Imax_1_rec) / fac0
    tot_c2_rec = Fraction(8, 5) * (Fraction(4, 3) + Imax_2_rec) / fac4
    tot_c1 = parse_rat(cert["reg2"]["tot_c1"], f"{lean_name}.tot_c1")
    tot_c2 = parse_rat(cert["reg2"]["tot_c2"], f"{lean_name}.tot_c2")
    check(tot_c1 == tot_c1_rec and tot_c2 == tot_c2_rec, f"{lean_name}: RegIIb tot_c mismatch vs derived!")

    b0_1 = parse_pos_int(cert["reg2"]["b0_1"], f"{lean_name}.b0_1")
    b0_2 = parse_pos_int(cert["reg2"]["b0_2"], f"{lean_name}.b0_2")
    check(tot_c1 * tot_c1 < Fraction(b0_1 ** 3), f"{lean_name}: tot_c1^2 >= b0_1^3")
    check(tot_c2 * tot_c2 < Fraction(b0_2 ** 3), f"{lean_name}: tot_c2^2 >= b0_2^3")
    check(fac0 * Fraction(b0_1 ** 2) >= Fraction(4) * R2 * Lam_fwd, f"{lean_name}: b0_1^2 < 4 R^2 Lam_fwd / fac0")
    check(fac0 * Fraction(b0_2 ** 2) >= Fraction(4) * R2 * Lam_fwd, f"{lean_name}: b0_2^2 < 4 R^2 Lam_fwd / fac0")

    # 5. Region III (re-derive EXACT 2D polynomials + eps_III + strict positive margin d_reg3!)
    s_max = Fraction(1, (2 * J0 + 1) ** 2)
    d_reg3 = None
    for ch_idx, ch_key, b0_int in [(1, "ch1", b0_1), (2, "ch2", b0_2)]:
        r3 = cert["reg3"][ch_key]
        check(parse_pos_int(r3["b0"], f"{lean_name}.{ch_key}.b0") == b0_int, f"{lean_name} RegIII {ch_key}: b0 mismatch")
        K_tr = parse_pos_int(r3["K_tr"], f"{lean_name}.{ch_key}.K_tr")
        M_w = parse_pos_int(r3["M_w"], f"{lean_name}.{ch_key}.M_w")
        x_max = Fraction(b0_int * b0_int)
        tau_max = x_max * s_max
        check(tau_max < Fraction(1, 2), f"{lean_name} RegIII {ch_key}: tau_max >= 1/2")
        check(x_max < Fraction(4 * (K_tr + 1) ** 2), f"{lean_name} RegIII {ch_key}: x_max >= 4(K_tr+1)^2")
        dx_max = K_tr + M_w + 3
        ds_max = K_tr + M_w + 3
        mat = [[Fraction(0)] * (ds_max + 1) for _ in range(dx_max + 1)]
        if ch_idx == 1:
            eps_Y = R * (int_abs_pow(phi1_u, 2 * K_tr) / (Fraction(1) - tau_max) + tau_max * int_abs_pow(phi0_u, 2 * K_tr + 2) / ((Fraction(1) - tau_max) ** 2)) * ((x_max / Fraction(4)) ** K_tr / Fraction(math.factorial(K_tr) ** 2))
            eps_W1 = R * (tau_max ** M_w) * (int_abs_pow(phi1_u, 2 * M_w) / (Fraction(1) - tau_max) + Fraction(M_w) * int_abs_pow(phi0_u, 2 * M_w) / ((Fraction(1) - tau_max) ** 2))
            eps_L = Fraction(1, 4) * x_max * R * (tau_max ** (M_w - 1)) * int_abs_pow(phi0_u, 2 * M_w) / (Fraction(1) - tau_max)
            eps_III = eps_Y + Fraction(2) * eps_W1 + eps_L
            mat[0][0] -= eps_III
            q_s = [Fraction(1)]; fsq = 1; p4 = 1
            for k in range(K_tr):
                if k > 0:
                    q_s = poly1_mul_frac(q_s, [Fraction(1), Fraction(-((2 * (k - 1) + 1) ** 2))])
                    fsq *= k * k; p4 *= 4
                pref = Fraction((-1) ** k, p4 * fsq)
                for m in range(M_w):
                    cmk = pref * R * (mom1(2 * m + 2 * k) + Fraction(m) * mom0(2 * m + 2 * k))
                    for j, qj in enumerate(q_s):
                        mat[k + m][j + m] += cmk * qj
            for m in range(2, M_w):
                mat[m][m] += R * (-mom1(2 * m) - Fraction(m) * mom0(2 * m))
            for m in range(3, M_w):
                cL = Fraction(1, 4) * R * mom0(2 * m)
                mat[m][m - 1] += cL; mat[m][m] -= cL
        else:
            eps_Y = R * (int_abs_pow(phi1_u, 2 * K_tr) + tau_max * int_abs_pow(phi0_u, 2 * K_tr + 2)) * ((x_max / Fraction(4)) ** K_tr / Fraction(math.factorial(K_tr) ** 2))
            eps_nonY = R * (tau_max ** M_w) * (int_abs_pow(phi1_u, 2 * M_w) + Fraction(6) * int_abs_pow(phi0_u, 2 * M_w))
            eps_L = Fraction(1, 4) * x_max * R * (tau_max ** (M_w - 1)) * int_abs_pow(phi0_u, 2 * M_w)
            eps_III = eps_Y + eps_nonY + eps_L
            mat[0][0] -= eps_III
            q_s = [Fraction(1)]; fsq = 1; p4 = 1
            for k in range(K_tr):
                if k > 0:
                    q_s = poly1_mul_frac(q_s, [Fraction(1), Fraction(-((2 * (k - 1) + 5) ** 2))])
                    fsq *= k * k; p4 *= 4
                pref = Fraction((-1) ** k, p4 * fsq)
                c1k = pref * R * mom1(2 * k)
                c0k = -pref * R * mom0(2 * k + 2)
                for j, qj in enumerate(q_s):
                    mat[k][j] += c1k * qj; mat[k + 1][j + 1] += c0k * qj
            for m in range(2, M_w):
                mat[m][m] += ((-1) ** m) * R * (-mom1(2 * m) + Fraction(6) * mom0(2 * m))
            for m in range(3, M_w):
                cL = ((-1) ** (m - 1)) * Fraction(1, 4) * R * mom0(2 * m)
                mat[m][m - 1] += cL; mat[m][m] -= cL
        check(eps_III == parse_rat(r3["eps_III"], f"{lean_name}.{ch_key}.eps_III"), f"{lean_name} RegIII {ch_key}: eps_III mismatch")
        while len(mat) > 1 and all(v == 0 for v in mat[-1]):
            mat.pop()
        max_c = max((j for r in mat for j, v in enumerate(r) if v != 0), default=0)
        mat = [r[: max_c + 1] for r in mat]

        boxes = r3["boxes"]
        check(isinstance(boxes, list) and len(boxes) > 0, f"{lean_name} RegIII {ch_key}: empty boxes")
        prev_bx = Fraction(0)
        for bi, bx in enumerate(boxes):
            ax = parse_rat(bx["ax"], f"{lean_name}.{ch_key}.box{bi}.ax")
            bx_ = parse_rat(bx["bx"], f"{lean_name}.{ch_key}.box{bi}.bx")
            ay = parse_rat(bx["ay"], f"{lean_name}.{ch_key}.box{bi}.ay")
            by_ = parse_rat(bx["by"], f"{lean_name}.{ch_key}.box{bi}.by")
            check(ax == prev_bx and ax < bx_ and ay == Fraction(0) and by_ == s_max, f"{lean_name} RegIII {ch_key} box {bi}: bad tiling")
            prev_bx = bx_
            sc = parse_pos_int(bx["scale"], f"{lean_name}.{ch_key}.box{bi}.scale")
            dy = parse_nonneg_int(bx["dy"], f"{lean_name}.{ch_key}.box{bi}.dy")
            check(isinstance(bx["mat"], list) and len(bx["mat"]) > 0, f"{lean_name}.{ch_key}.box{bi}.mat empty")
            A_int = [[parse_int(v, f"{lean_name}.{ch_key}.box{bi}.mat[{ri}][{ci}]") for ci, v in enumerate(row)] for ri, row in enumerate(bx["mat"])]
            sub = poly2_shift_scale_exact(mat, ax, bx_, ay, by_)
            check(len(A_int) == len(sub), f"{lean_name} RegIII {ch_key} box {bi}: row count mismatch")
            for i, row in enumerate(sub):
                if len(row) <= dy + 1:
                    comp_r = row + [Fraction(0)] * (dy + 1 - len(row))
                else:
                    comp_r = list(row[: dy + 1])
                    for j in range(dy + 1, len(row)):
                        if row[j] < 0:
                            comp_r[0] += row[j]
                check(len(A_int[i]) == dy + 1, f"{lean_name} RegIII {ch_key} box {bi} row {i}: col len != dy+1")
                for j in range(dy + 1):
                    check(Fraction(A_int[i][j], sc) <= comp_r[j], f"{lean_name} RegIII {ch_key} box {bi} ({i},{j}): int floor > exact!")
            mb2 = min_bernstein_2d(A_int, dy)
            check(mb2 is not None and mb2 >= 0, f"{lean_name} RegIII {ch_key} box {bi}: 2D Bernstein FAILED!")
            m3 = mb2 / Fraction(sc)
            d_reg3 = m3 if d_reg3 is None else min(d_reg3, m3)
        check(prev_bx == x_max, f"{lean_name} RegIII {ch_key}: tiling does not reach x_max")
    check(d_reg3 is not None and d_reg3 > 0, f"{lean_name}: Region III strict positive margin <= 0")

    # 6. INDEPENDENT Cut-out closure (re-derive C_cut_half, c_II, c_imp_cubed, eps_max, M*b_max floor, and all-eps delta_A/B > 0!)
    C_p1 = sum(abs(phi1_u[k]) * ((eps_cap / R) ** (k - 1)) for k in range(1, len(phi1_u))) / R
    C_p0 = sum(abs(phi0_u[k]) * ((eps_cap / R) ** (k - 1)) for k in range(1, len(phi0_u))) / R
    z_hi = Fraction(1, 400)
    K_g_ub = (Fraction(1) + z_hi) / (Fraction(1) - z_hi)
    # On the cone b <= b_max (with c_imp^3 < 1 => b^2 eps^2 = c_imp^2 eps^{2/3} < (1/20)^{2/3} and l(l+1)t p^2 <= (b^2/4) eps^2 <= 1/4000 for eps <= 1/20):
    K_0_max = max(
        Fraction(1, 4000) / (Fraction(1) - z_hi) + Fraction(2) * z_hi / ((Fraction(1) - z_hi) ** 2),
        Fraction(1, 4000) + z_hi * (Fraction(2) + Fraction(8) * z_hi),
    )
    C_cut_half = Fraction(1, 2) * (C_p1 * K_g_ub + C_p0 * K_0_max)
    c_II = min(
        w0 * (Fraction(1) - tot_c1 / _b0_pow32_lo(b0_1)),
        w0 * (Fraction(1) - tot_c2 / _b0_pow32_lo(b0_2)),
    )
    c_imp_cubed_rec = c_II / ((R ** 3) * C_cut_half)
    c_imp_cubed = parse_rat(cert["cutoff"]["c_imp_cubed"], f"{lean_name}.c_imp_cubed")
    check(c_imp_cubed == c_imp_cubed_rec, f"{lean_name}: c_imp_cubed mismatch vs derived!")
    check(Fraction(0) < c_imp_cubed < Fraction(1), f"{lean_name}: c_imp^3 out of (0,1)")

    # Derive uniform eps_max across ALL 4 regions (Regions I, IIa, III via strict margins; Region IIb via c_imp^3)
    min_margin_all = min(d_reg1, d_reg2a, d_reg3)
    eps_max_sq = min(Fraction(1, 400), min_margin_all / C_cut_half)
    check(eps_max_sq > 0, f"{lean_name}: derived eps_max_sq <= 0")
    # Downward-rounded eps_max at 10^-6 resolution: eps_max_lo^2 <= eps_max_sq
    eps_max_lo = Fraction(math.isqrt((eps_max_sq.numerator * (10 ** 12)) // eps_max_sq.denominator), 10 ** 6)
    check(eps_max_lo > 0 and eps_max_lo * eps_max_lo <= eps_max_sq, f"{lean_name}: derived eps_max_lo invalid")
    # Exact cone spin-enhanced bound (b_max^2/4)*eps^2 <= 1/4000 <=> (c_imp^3)^2 * eps^2 <= 10^-9:
    check((c_imp_cubed ** 2) * (eps_max_lo ** 2) <= Fraction(1, 10**9),
          f"{lean_name}: cone spin-enhanced bound l(l+1)t eps^2 <= 1/4000 failed!")

    # Certified downward-rounded M*b_max floor (0.01 resolution) via pure-integer icbrt:
    rhs_b3 = c_imp_cubed / (eps_max_lo * eps_max_lo)
    b_int = icbrt((rhs_b3.numerator * (100 ** 3)) // rhs_b3.denominator)
    mb_floor_rat = Fraction(b_int, 100)
    check((mb_floor_rat ** 3) * (eps_max_lo ** 2) <= c_imp_cubed, f"{lean_name}: M*b_max floor invalid")
    check((Fraction(b_int + 1, 100) ** 3) * (eps_max_lo ** 2) > c_imp_cubed, f"{lean_name}: M*b_max floor not tight")

    # Exact coefficient-tail proof that phi_1(p)/p > 0 for ALL p in (0, eps_max_lo] => delta_A(eps) > 0 and delta_B(eps) > 0 on ALL (0, eps_max_lo]!
    check(phi1_u[1] > 0, f"{lean_name}: phi1_u[1] <= 0")
    u_em = eps_max_lo / R
    phi1_tail_ub = sum(abs(phi1_u[k]) * (u_em ** (k - 1)) for k in range(2, len(phi1_u)))
    check(phi1_tail_ub < phi1_u[1], f"{lean_name}: phi_1(p)/p positivity tail bound failed on (0, eps_max_lo]!")
    delta_A_max = R * sum(phi1_u[k] * (u_em ** (k + 1)) / Fraction(k + 1) for k in range(len(phi1_u)))
    delta_B_max = Fraction(4) * (R ** 3) * sum(phi1_u[k] * (u_em ** (k + 3)) / Fraction(k + 3) for k in range(len(phi1_u)))
    check(delta_A_max > 0 and delta_B_max > 0, f"{lean_name}: delta_A/B(eps_max) <= 0")

    # 7. Full comment-stripped declaration-level JSON <-> Lean sync!
    lpath = os.path.join(LEAN_DIR, f"{lean_name}.lean")
    with open(lpath) as fp:
        decls = parse_lean_decls(fp.read())
    require_def_eq(decls, f"{pfx}R", _q_lit(R), lean_name)
    require_def_eq(decls, f"{pfx}TSplit", _q_lit(t_split), lean_name)
    require_def_eq(decls, f"{pfx}J0", str(J0), lean_name)
    require_def_eq(decls, f"{pfx}B0Ch1", str(b0_1), lean_name)
    require_def_eq(decls, f"{pfx}B0Ch2", str(b0_2), lean_name)
    require_def_eq(decls, f"{pfx}LamFwd", _q_lit(Lam_fwd), lean_name)
    require_def_eq(decls, f"{pfx}G1Floor", _q_lit(g1_floor), lean_name)
    require_def_eq(decls, f"{pfx}Phi1U", "[" + ", ".join(_q_lit(x) for x in phi1_u) + "]", lean_name)
    require_def_eq(decls, f"{pfx}Phi0U", "[" + ", ".join(_q_lit(x) for x in phi0_u) + "]", lean_name)
    require_def_eq(decls, f"{pfx}L1_1", _q_lit(L1_1), lean_name)
    require_def_eq(decls, f"{pfx}L1_4p2", _q_lit(L1_4p2), lean_name)
    require_def_eq(decls, f"{pfx}AExact", _q_lit(A_exact), lean_name)
    require_def_eq(decls, f"{pfx}BMExact", _q_lit(B_M_exact), lean_name)
    require_def_eq(decls, f"{pfx}W0", _q_lit(w0), lean_name)
    require_def_eq(decls, f"{pfx}CPoleUb", str(C_pole_int), lean_name)

    def _fmt_int_certs(ics):
        return "[" + ", ".join(
            f"⟨{_q_lit(parse_rat(ic['a']))}, {_q_lit(parse_rat(ic['b']))}, {ic['extra']}, {_int_list_lit(ic['poly'])}⟩"
            for ic in ics
        ) + "]"

    for fk in ("G11", "G21", "fwd1", "fwd2"):
        require_def_eq(decls, f"{pfx}Fwd_{fk}", _fmt_int_certs(cert["fwd_certs"][fk]), lean_name)
    for ch_key, spins in [("ch1", ch1_spins), ("ch2", ch2_spins)]:
        for bi in range(0, len(spins), 4):
            sub_s = spins[bi : bi + 4]
            items = [f"({l}, {_fmt_int_certs(cert['reg1'][ch_key][str(l)])})" for l in sub_s]
            require_def_eq(decls, f"{pfx}Reg1_{ch_key}_b{bi // 4}", "[" + ", ".join(items) + "]", lean_name)
    require_decl_contains(decls, "theorem", f"{pfx}_reg2_exact_gates_ok", _q_lit(r2a_ch1), lean_name)
    require_decl_contains(decls, "theorem", f"{pfx}_reg2_exact_gates_ok", _q_lit(r2a_ch2), lean_name)
    require_decl_contains(decls, "theorem", f"{pfx}_reg2_exact_gates_ok", _q_lit(tot_c1), lean_name)
    require_decl_contains(decls, "theorem", f"{pfx}_reg2_exact_gates_ok", _q_lit(tot_c2), lean_name)
    require_decl_contains(decls, "theorem", f"{pfx}_reg2_exact_gates_ok", _q_lit(c_imp_cubed), lean_name)
    for ch_key in ("ch1", "ch2"):
        boxes_ch = cert["reg3"][ch_key]["boxes"]
        for bi, bx in enumerate(boxes_ch):
            require_def_eq(decls, f"{pfx}Reg3_{ch_key}_box{bi}", _poly2_lit(bx["mat"]), lean_name)
        rects_lit = "[" + ", ".join(
            f"({_q_lit(parse_rat(bx['ax']))}, {_q_lit(parse_rat(bx['bx']))}, {_q_lit(parse_rat(bx['ay']))}, {_q_lit(parse_rat(bx['by']))})"
            for bx in boxes_ch
        ) + "]"
        require_decl_contains(decls, "theorem", f"{pfx}_reg3_{ch_key}_tiles_domain", rects_lit, lean_name)

    # Exact declaration-bounded CompositionalInterface & headline theorem check
    iface_name = f"{lean_name}CompositionalInterface"
    thm_map = {
        "EMGlobalWGC": "em_global_wgc_exact_bound",
        "EMMixedWGC": "em_mixed_wgc_exact_bound",
        "EMF2WCausality": "em_f2w_causality_exact_bound",
    }
    D_lcm = math.lcm(A_exact.denominator, B_M_exact.denominator, L1_1.denominator, L1_4p2.denominator)
    iface_nums = [
        ("D_lcm", D_lcm),
        ("A_num", int(A_exact * D_lcm)),
        ("B_num", int(B_M_exact * D_lcm)),
        ("C_num", C_pole_int * D_lcm),
    ]
    if L1_4p2 > 0:
        iface_nums.append(("K_num", int(L1_4p2 * D_lcm)))
    for tag_n, val_n in iface_nums:
        require_decl_contains(decls, "structure", iface_name, f"ofNatR (R := R) {val_n}", lean_name)
        require_decl_contains(decls, "theorem", thm_map[lean_name], f"ofNatR (R := R) {val_n}", lean_name)

    cert["_derived"] = {
        "eps_max_lo": eps_max_lo,
        "mb_floor_rat": mb_floor_rat,
        "c_imp_cubed": c_imp_cubed,
        "C_cut_half": C_cut_half,
        "d_reg1": d_reg1,
        "d_reg2a": d_reg2a,
        "d_reg3": d_reg3,
        "delta_A_max": delta_A_max,
    }
    print(f"  PASS: {lean_name}: A_log={float(A_exact):.6f} (A_bmax={float(Fraction(3,2)*A_exact):.6f}), B_M={float(B_M_exact):.6f}, C_pole<={C_pole_int}, RegI=({len(ch1_spins)}+{len(ch2_spins)} spins, d={float(d_reg1):.2e}), RegIIa=({float(r2a_ch1):.3f},{float(r2a_ch2):.3f}), RegIII=({len(cert['reg3']['ch1']['boxes'])}+{len(cert['reg3']['ch2']['boxes'])} boxes, d={float(d_reg3):.2e}), c_imp^3={float(c_imp_cubed):.8f}, eps_max={float(eps_max_lo):.6f}, M*b_max>={float(mb_floor_rat):.2f}, delta_A(eps_max)={float(delta_A_max):.2e}; full declaration-level Lean synced.")
    return cert


# ==============================================================================
# UV-Completion Regression Suite (HMRV Table 3) +
# Complete Exact-Fraction HMRV Table 2 Audit (Both Signs, l=2, l=4, l<=40)
# ==============================================================================

def verify_uv_completions_and_hmrv_table2(certs: dict, t2_rows_override=None) -> None:
    print("\n[UV+T2] Running HMRV Table 3 UV-Completion Regression Suite & HMRV Table 2 Exact-Fraction Audit...")
    A_g = parse_rat(certs["glob"]["A_exact"])
    B_g = parse_rat(certs["glob"]["B_M_exact"])
    A_m = parse_rat(certs["mix"]["A_exact"])
    B_m = parse_rat(certs["mix"]["B_M_exact"])
    kap = parse_rat(certs["mix"]["L1_4p2"])
    A_f = parse_rat(certs["f2w"]["A_exact"])
    B_f = parse_rat(certs["f2w"]["B_M_exact"])
    lam_g = parse_rat(certs["f2w"]["L1_1"])

    # Exact rational lower bracket for ln(10^5) = 11.51292546... (eps = 1e-5 < 2.1e-5, strictly inside all 3 certified EM domains!)
    # Derived cleanly via 5 * (ln 2 + ln(5/4) + 2 ln 2) = 5 * (3 ln 2 + ln(5/4)):
    l2_lo, _ = exact_ln2_bracket()
    # ln(5/4) = 2 * sum_{k>=0} (1/9)^(2k+1)/(2k+1) > 2*(1/9 + 1/(3*729))
    ln_5_4_lo = Fraction(2) * (Fraction(1, 9) + Fraction(1, 3 * 729) + Fraction(1, 5 * 59049))
    L_ir_lo = Fraction(115129, 10000)
    check(L_ir_lo < Fraction(5) * (Fraction(3) * l2_lo + ln_5_4_lo), "L_ir_lo not below exact ln(10^5)")
    pi_lo, pi_hi = exact_machin_pi_bracket()
    eps_uv = Fraction(1, 10**5)
    check(eps_uv <= certs["glob"]["_derived"]["eps_max_lo"], "UV eps exceeds EMGlobalWGC eps_max")
    check(eps_uv <= certs["mix"]["_derived"]["eps_max_lo"], "UV eps exceeds EMMixedWGC eps_max")
    check(eps_uv <= certs["f2w"]["_derived"]["eps_max_lo"], "UV eps exceeds EMF2WCausality eps_max")
    P_g = A_g * L_ir_lo - B_g + Fraction(121) * eps_uv
    P_m = A_m * L_ir_lo - B_m + Fraction(18) * eps_uv
    P_f = A_f * L_ir_lo - B_f + Fraction(133) * eps_uv

    def _delta_A_at(c_obj, eps_q: Fraction) -> Fraction:
        R_q = parse_rat(c_obj["R"])
        p1_q = [parse_rat(x) for x in c_obj["phi1_u"]]
        u_q = eps_q / R_q
        return R_q * sum(p1_q[k] * (u_q ** (k + 1)) / Fraction(k + 1) for k in range(len(p1_q)))

    dA_g = _delta_A_at(certs["glob"], eps_uv)
    dA_m = _delta_A_at(certs["mix"], eps_uv)
    dA_f = _delta_A_at(certs["f2w"], eps_uv)
    check(Fraction(0) < dA_g < Fraction(1) and Fraction(0) < dA_m < Fraction(1) and Fraction(0) < dA_f < lam_g,
          "UV delta_A out of valid range")

    alpha = Fraction(1, 137)
    # Exact HMRV arXiv:2203.08164 Eqs. (4.3)-(4.5) & Table 3 dimensionless couplings:
    # g_2 M^2 M_P^2 = g2_hat * alpha^2 * (M_P/M)^2 + g2'_hat * alpha,  beta^2 M^4 = (beta_hat * alpha)^2
    # QED (M = 2 m_e): g2_hat = 176/45, g2'_hat = -22/(45 pi), beta_hat = -1/(180 pi)
    # sQED (M = 2 m_s): g2_hat = 32/45, g2'_hat = -4/(45 pi), beta_hat = +1/(360 pi)
    # W+/- (M = 2 m_W, Table 3 g_2 = 14 alpha^2 / (5 m_W^4)): g2_hat = 224/5
    a_gdom = Fraction(1, 10**6)
    models = [
        ("Tree Scalar (g=0.1, M_P/M=1e3)",
         Fraction(40000), Fraction(40000), Fraction(0), Fraction(0)),
        ("Tree Axion  (g=0.1, M_P/M=1e3)",
         Fraction(40000), Fraction(40000), Fraction(0), Fraction(0)),
        ("QED (alpha=1/137, M/M_P=1e-2, M=2m_e)",
         Fraction(176, 45) * (alpha ** 2) * Fraction(10**4) - Fraction(22, 45) * alpha / pi_lo,
         Fraction(176, 45) * (alpha ** 2) * Fraction(10**4) - Fraction(22, 45) * alpha / pi_hi,
         (Fraction(1, 180) * alpha / pi_hi) ** 2,
         (Fraction(1, 180) * alpha / pi_lo) ** 2),
        ("QED grav-dom (alpha=1e-6, M/M_P=0.1)",
         Fraction(176, 45) * (a_gdom ** 2) * Fraction(100) - Fraction(22, 45) * a_gdom / pi_lo,
         Fraction(176, 45) * (a_gdom ** 2) * Fraction(100) - Fraction(22, 45) * a_gdom / pi_hi,
         (Fraction(1, 180) * a_gdom / pi_hi) ** 2,
         (Fraction(1, 180) * a_gdom / pi_lo) ** 2),
        ("sQED (alpha=1/137, M/M_P=1e-2, M=2m_s)",
         Fraction(32, 45) * (alpha ** 2) * Fraction(10**4) - Fraction(4, 45) * alpha / pi_lo,
         Fraction(32, 45) * (alpha ** 2) * Fraction(10**4) - Fraction(4, 45) * alpha / pi_hi,
         (Fraction(1, 360) * alpha / pi_hi) ** 2,
         (Fraction(1, 360) * alpha / pi_lo) ** 2),
        ("W+/- sector (alpha=1/137, M/M_P=1e-2, M=2m_W)",
         Fraction(224, 5) * (alpha ** 2) * Fraction(10**4),
         Fraction(224, 5) * (alpha ** 2) * Fraction(10**4),
         Fraction(0), Fraction(0)),
        ("Extreme spin-2 tree (beta^2=g2/4)",
         Fraction(100), Fraction(100), Fraction(25), Fraction(25)),
    ]
    for name, g2_lo, g2_hi, b2_lo, b2_hi in models:
        check(g2_lo <= g2_hi and b2_lo <= b2_hi, f"UV model {name}: invalid interval")
        # Evaluate the EXACT stated finite-cutoff inequalities conservatively using interval endpoints:
        check((Fraction(1) - dA_g) * g2_lo >= -P_g, f"UV model {name} violated EMGlobalWGC!")
        check((Fraction(1) - dA_m) * g2_lo + kap * b2_lo >= -P_m, f"UV model {name} violated EMMixedWGC!")
        check(b2_hi <= (lam_g - dA_f) * g2_lo + P_f, f"UV model {name} violated EMF2WCausality!")
        print(f"    UV OK: {name:40s} (g2_d={float(g2_lo):10.3e}, b2_d={float(b2_hi):10.3e})")

    # 2. Complete Exact-Fraction HMRV Table 2 Audit (arXiv:2203.08164 Eq. 3.11, 3.27, Table 2)
    def hmrv_mom3(c1: Fraction, c2: Fraction, c3: Fraction, power_p: int) -> Fraction:
        def beta3(m: int) -> Fraction:
            return Fraction(6, (m + 1) * (m + 2) * (m + 3) * (m + 4))
        return c1 * beta3(power_p + 1) + c2 * beta3(power_p + 2) + c3 * beta3(power_p + 3)

    def expand_phi_hmrv(c1: Fraction, c2: Fraction, c3: Fraction):
        w = [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)]
        q = [Fraction(0), c1, c2, c3]
        res = [Fraction(0)] * 7
        for i, a in enumerate(w):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    l2_lo, l2_hi = exact_ln2_bracket()
    pi4_lo, pi4_hi = pi_lo / Fraction(4), pi_hi / Fraction(4)

    def int_pk_over_1pp2(k: int):
        if k == 0:
            return (Fraction(0), Fraction(0), Fraction(1))
        if k == 1:
            return (Fraction(0), Fraction(1, 2), Fraction(0))
        r, cl, cp = int_pk_over_1pp2(k - 2)
        return (Fraction(1, k - 1) - r, -cl, -cp)

    def eval_F2_l4_t1_bracket(c1, c2, c3, d1, d2, d3):
        """Exact Fraction bracket for F_2^{flip}(l=4, t=1) = int_0^1 [phi_1 I_{g,2}(4,p^2) - phi_0 I_{0,2}(4,p^2)] dp."""
        p1 = expand_phi_hmrv(c1, c2, c3)
        p0 = expand_phi_hmrv(d1, d2, d3)
        rat, cl, cp = Fraction(0), Fraction(0), Fraction(0)
        for k, a in enumerate(p1):
            rat += a * (Fraction(2, k + 1) - Fraction(14, k + 3) + Fraction(28, k + 5))
            r, l, p = int_pk_over_1pp2(k)
            rat -= a * r; cl -= a * l; cp -= a * p
        for k, a in enumerate(p0):
            rat += a * (Fraction(-14, k + 1) + Fraction(14, k + 3) - Fraction(14, k + 5) + Fraction(28, k + 7))
            r, l, p = int_pk_over_1pp2(k)
            rat += Fraction(14) * a * r; cl += Fraction(14) * a * l; cp += Fraction(14) * a * p
        lo = rat + (cl * l2_lo if cl >= 0 else cl * l2_hi) + (cp * pi4_lo if cp >= 0 else cp * pi4_hi)
        hi = rat + (cl * l2_hi if cl >= 0 else cl * l2_lo) + (cp * pi4_hi if cp >= 0 else cp * pi4_lo)
        return lo, hi

    def eval_F1_exact_poly(c1, c2, c3, d1, d2, d3, l: int, t: Fraction, sgn_I0: int) -> Fraction:
        """Exact Fraction evaluation of Channel 1 F_1(l, t) (polynomial in z = t p^2 after pole cancellation)."""
        Pl = exact_legendre_coeffs(l)
        lam = Fraction(l * (l + 1))
        num_g1 = list(Pl)
        if len(num_g1) < 2:
            num_g1 += [Fraction(0)] * (2 - len(num_g1))
        num_g1[1] -= Fraction(1)
        poly_g1 = div_by_1_minus_z(num_g1)
        one_m_Pl = [-c for c in Pl]; one_m_Pl[0] += Fraction(1)
        q1 = div_by_1_minus_z(one_m_Pl)
        inner = [-c for c in q1]
        if len(inner) < 2:
            inner += [Fraction(0)] * (2 - len(inner))
        inner[1] += lam
        poly_01 = [Fraction(0)] + div_by_1_minus_z(inner)
        tot = Fraction(0)
        tk = Fraction(1)
        for k in range(max(len(poly_g1), len(poly_01))):
            if k < len(poly_g1) and poly_g1[k] != 0:
                tot += poly_g1[k] * tk * hmrv_mom3(c1, c2, c3, 2 * k)
            if k < len(poly_01) and poly_01[k] != 0:
                tot += Fraction(sgn_I0) * poly_01[k] * tk * hmrv_mom3(d1, d2, d3, 2 * k)
            tk *= t
        return tot

    default_t2_rows = [
        ("theta=pi/2 ", "58.8508", "-95.2201", "-166.4664", "-855.8213", "3129.6066", "-2676.5321", Fraction(-8983, 100), Fraction(-8982, 100), Fraction(-5957, 100), Fraction(-5956, 100)),
        ("theta=5pi/8", "59.5901", "-96.4164", "-168.5580", "-866.5732", "3168.9249", "-2710.1583", Fraction(-9096, 100), Fraction(-9095, 100), Fraction(-6032, 100), Fraction(-6030, 100)),
        ("theta=3pi/4", "39.0239", "117.0110", "-377.2315", "-175.9453", "643.4036", "-550.2567", Fraction(-1834, 100), Fraction(-1832, 100), Fraction(-1214, 100), Fraction(-1213, 100)),
        ("theta=7pi/8", "16.5636", "49.6517", "-21.65410", "300.0060", "-760.9365", "409.8483", Fraction(-7443, 100), Fraction(-7442, 100), Fraction(-5694, 100), Fraction(-5692, 100)),
        ("theta=pi   ", "11.0348", "33.0782", "-14.4261", "199.92585", "-507.1523", "273.2191", Fraction(-4958, 100), Fraction(-4957, 100), Fraction(-3793, 100), Fraction(-3792, 100)),
    ]
    t2_rows = default_t2_rows if t2_rows_override is None else t2_rows_override
    dA_round = Fraction(5, 10**5) * (Fraction(2, 140) + Fraction(2, 280) + Fraction(2, 504))
    dB_round = Fraction(5, 10**5) * (Fraction(1, 504) + Fraction(1, 840) + Fraction(1, 1320))
    dF1_l2_t1_round = Fraction(5, 10**5) * Fraction(7, 420)
    # Exact point-specific 0.5e-4 rounding budget for F_1(l=2, t=100/101) = sum c_k (beta3(k) - (600/101)*beta3(k+2)):
    def _b3(m: int) -> Fraction:
        return Fraction(6, (m + 1) * (m + 2) * (m + 3) * (m + 4))
    dF1_l2_t101_round = Fraction(5, 10**5) * sum(abs(_b3(k) - Fraction(600, 101) * _b3(k + 2)) for k in (1, 2, 3))
    check(dF1_l2_t1_round <= Fraction(834, 10**9) and dF1_l2_t101_round <= Fraction(844, 10**9),
          f"Unexpected F1(2,t) rounding budget: {float(dF1_l2_t1_round)}, {float(dF1_l2_t101_round)}")
    # Exact worst-case 0.5e-4 rounding budget for F_2^{flip}(l=4, t=1) via basis linearity:
    f2_l4_sens = Fraction(0)
    for b_idx in range(6):
        e_vec = [Fraction(0)] * 6
        e_vec[b_idx] = Fraction(1)
        b_lo, b_hi = eval_F2_l4_t1_bracket(*e_vec)
        f2_l4_sens += max(abs(b_lo), abs(b_hi))
    dF2_flip_round = Fraction(5, 10**5) * f2_l4_sens
    check(dF2_flip_round <= Fraction(229, 10**8), f"Unexpected F2_flip(4,1) rounding budget: {float(dF2_flip_round)}")
    for label, c1s, c2s, c3s, d1s, d2s, d3s, f1_lo, f1_hi, f95_lo, f95_hi in t2_rows:
        c1, c2, c3, d1, d2, d3 = [Fraction(s) for s in (c1s, c2s, c3s, d1s, d2s, d3s)]
        a_diff = hmrv_mom3(c1, c2, c3, 2) - hmrv_mom3(d1, d2, d3, 2)
        b_flip = -hmrv_mom3(d1, d2, d3, 4)
        f1_l2_t1 = hmrv_mom3(c1, c2, c3, 0) - Fraction(6) * hmrv_mom3(c1, c2, c3, 2)
        f1_l2_t101 = hmrv_mom3(c1, c2, c3, 0) - Fraction(600, 101) * hmrv_mom3(c1, c2, c3, 2)
        f2_l4_lo, f2_l4_hi = eval_F2_l4_t1_bracket(c1, c2, c3, d1, d2, d3)
        # Literally printed +I_0 convention: strongly negative inside l <= 40 (exact 2-decimal enclosures)!
        f1_lit_40_1 = eval_F1_exact_poly(c1, c2, c3, d1, d2, d3, 40, Fraction(1), +1)
        f1_lit_40_95 = eval_F1_exact_poly(c1, c2, c3, d1, d2, d3, 40, Fraction(19, 20), +1)
        check(f1_lo <= f1_lit_40_1 <= f1_hi, f"F1_lit(40,1) outside exact 2-decimal enclosure for {label}: {float(f1_lit_40_1)}")
        check(f95_lo <= f1_lit_40_95 <= f95_hi, f"F1_lit(40,19/20) outside exact 2-decimal enclosure for {label}: {float(f1_lit_40_95)}")
        # Under alternative -I_0 sign, check all 21 even Channel-1 spins l = 0,2,...,40 at sampled t in {100/101, 1/2, 1/10}:
        for l_chk in range(0, 41, 2):
            for t_chk in (Fraction(100, 101), Fraction(1, 2), Fraction(1, 10)):
                v1 = eval_F1_exact_poly(c1, c2, c3, d1, d2, d3, l_chk, t_chk, -1)
                check(v1 > Fraction(-1, 10**5), f"Unexpected Ch1(-I_0) negativity for {label} at l={l_chk}, t={t_chk}: {float(v1)}")
        check(abs(a_diff) > dA_round * 100, f"Expected |A_diff| >> rounding bound in HMRV Table 2 {label}")
        check(b_flip > dB_round * 10, f"Expected B_flip > 0 beyond rounding bound in HMRV Table 2 {label}")
        check(f2_l4_hi < Fraction(-100) * dF2_flip_round, f"Expected F2_flip(4,1) < -100 * rounding budget for {label}")
        if "7pi/8" in label:
            check(f1_l2_t1 == Fraction(-15761, 1050000), f"Expected exact F1(2,1)=-15761/1050000 for {label}")
            check(abs(f1_l2_t101) < dF1_l2_t101_round, f"Expected F1(2,100/101) within point-specific rounding of 0 for {label}")
        if "theta=pi " in label:
            check(f1_l2_t1 == Fraction(-20999, 2100000), f"Expected exact F1(2,1)=-20999/2100000 for {label}")
            check(abs(f1_l2_t101) < dF1_l2_t101_round, f"Expected F1(2,100/101) within point-specific rounding of 0 for {label}")
        print(
            f"    HMRV Table 2 ({label}): A_diff={float(a_diff):+.6f}, B_flip={float(b_flip):+.3e}, "
            f"F1(2,1)={float(f1_l2_t1):+.6f}, F2_flip(4,1)={float(f2_l4_hi):+.6f} (|err|<={float(dF2_flip_round):.2e}), "
            f"F1_lit(40,19/20)={float(f1_lit_40_95):+.2f}"
        )
    print("  PASS: All 7 partial UV completions pass all 3 exact finite-cutoff bounds (interval-safe Fraction); all 5 HMRV Table 2 rows verified in exact Fraction (literal +I_0 enclosures, flipped -I_0, A_diff, B_flip > 0, F1(2,1), F2_flip(4,1) < -100*dF2_round, and all 21 even Ch1 spins l<=40 at sampled t in {100/101, 1/2, 1/10}).")


if __name__ == "__main__":
    c_glob = verify_em_certificate("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob", "2/4")
    c_mix = verify_em_certificate("cert_em_mixedwgc.json", "EMMixedWGC", "emMix", "3/4")
    c_f2w = verify_em_certificate("cert_em_f2wcausality.json", "EMF2WCausality", "emF2W", "4/4")
    verify_uv_completions_and_hmrv_table2({"glob": c_glob, "mix": c_mix, "f2w": c_f2w})
    print("\n=================================================================")
    print("ALL 3 4D EINSTEIN-MAXWELL CERTIFICATES + UV/TABLE-2 AUDIT 100% VERIFIED!")
    print("=================================================================")
