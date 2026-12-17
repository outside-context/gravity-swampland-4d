#!/usr/bin/env python3
"""Zero-dependency stdlib exact-rational verifier for gravitational EFT positivity certificates.

Safe under `python3 -B -O` (uses explicit `require()` checks; zero bare `assert`s).
Independently re-derives and checks in exact rational arithmetic (`fractions.Fraction`):
  1. All-Spin, Continuous-Mass `D >= 5` Certificate (`certs/lean_pkg_sharp_D5.json`):
     - Pinned parameters (`R = 24/25`, `J0 = 38`, `b0_eff = 27`, `K_tr = 38`, `M_w = 5`),
     - Exact moments (`2*int f = 1`, `int p^2 f = 0`, `int f/p^2 = 578044175/18450432`, vanish-4 at u=1,
       `c_lead = -4 c_3 = 14583579/4576 > 0`),
     - Reconstructed `-A(t_eff) >= 0` and `B(t_eff) >= 0` on `[0, 576/625]` with positive scale + floor + Bernstein checks,
     - Region I (all 19 low spins `J = 0, 2, ..., 36`, 45 intervals): midpoint geometric lower polynomials reconstructed
       directly from `f_u`, positive scale + exact floor + scaled Bernstein checks,
     - Region II (all 50x18 = 900 boxes): independently re-derives `N_2(u, t_eff)` from `f_u`, checks `|N_2| <= M_up`
       via exact 2D Bernstein on every box, checks `d_bar^2 * (1 - t_hi u_hi^2)^9 >= 1`, and checks the strict slice
       bound `10000 * S <= 265619 * c_lead < 270000 * c_lead` on all 18 slices,
     - Region III (`J >= 38`, `b_eff <= 27`): independently reconstructs `Q_III(beta, t_eff) - eps_III` from `f_u`,
       checks rectangular matrix shapes, positive scale, exact floor inequalities, and 2D scaled Bernstein positivity.
  2. Model IR-Regulated `D = 4` Global PD Certificate (`certs/lean_pkg_dim4_ir.json`):
     - Askey exponent admissibility (`1 <= k <= 3`, `m >= k + 2`) and nonnegative weights `c_{k,m} >= 0`,
     - Exact reconstruction of `g_u`, `h0_u`, moments, `c_1`, `B4_poly`,
     - Exact symbolic check of endpoint regularity `U(1) = U'(1) = U''(1) = 0` identically in `t_eff`,
     - Exact reconstruction of `Q_3(u, t_eff) = (1 - t_eff u^2)^5 (U'' - u U''') / (1 - u)`,
     - Pairwise interior disjointness of all 18 boxes + exact area `81/100` + rectangular shape + positive scale +
       floor + 2D scaled Bernstein positivity,
     - Independent reconstruction of `-A_4(t_eff)` and `B_4(t_eff)` from `g_u` with positive scale + floor + Bernstein checks,
     - Independent exact Bernstein certification of `H(u) = M_{r,-} + r_u(u) >= 0` on `[0, 1]`,
     - Exact Taylor proof `e^9 > 8100` (`ln 90 < 9/2`) and pinned rational bound `6773377868108149447 / 28311448964198400 < 240`.
  3. Exact Symbolic Checks:
     - Three-way identification of `P_J^{(5)}(1 - 2z)` (Region I `{}_2F_1`, Region II Chebyshev `U_J/(J+1)`,
       Region III finite product series) for all even `J = 0, 2, ..., 38`,
     - 12 finite Gegenbauer dimension-transfer identities (`D = 6, 7, 10 <- D = 5`, `J = 2, 4, 6, 8`),
     - Global PD single-term baseline constants (`K = 48 -> 1785`, `K = 64 -> 15477/5`).
  4. Exact JSON <-> Lean Literal Identity Cross-Check (`lean/EftGrav/SharpAllSpinD5.lean`, `Dim4IRBound.lean`).
"""
from __future__ import annotations

import json
import math
import re
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def load_json_strict(path: Path) -> dict:
    """Strict JSON loader rejecting duplicate keys and nonstandard NaN/Infinity constants."""
    def _no_dups(pairs):
        obj = {}
        for k, v in pairs:
            require(k not in obj, f"JSON duplicate key {k!r} in {path.name}")
            obj[k] = v
        return obj
    def _no_const(tok):
        raise RuntimeError(f"VERIFICATION FAILED: JSON nonstandard constant {tok!r} in {path.name}")
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_no_dups, parse_constant=_no_const)


def require_pos_int(val: object, name: str) -> int:
    require(type(val) is int and val > 0, f"{name} must be a positive integer, got {val!r}")
    return val  # type: ignore[return-value]


def require_nonneg_int(val: object, name: str) -> int:
    require(type(val) is int and val >= 0, f"{name} must be a non-negative integer, got {val!r}")
    return val  # type: ignore[return-value]


def parse_rat(pair: object, name: str) -> F:
    require(
        isinstance(pair, (list, tuple)) and len(pair) == 2 and type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0,
        f"Invalid rational pair for {name}: {pair!r}",
    )
    return F(pair[0], pair[1])  # type: ignore[index]


def require_int_vec(vec: object, expected_len: int, name: str) -> list[int]:
    require(
        isinstance(vec, list) and len(vec) == expected_len and all(type(c) is int for c in vec),
        f"{name} must be an int list of length {expected_len}",
    )
    return vec  # type: ignore[return-value]


def require_matrix_shape(A: object, dx: int, dy: int, name: str) -> list[list[int]]:
    require(isinstance(A, list) and len(A) == dx + 1, f"{name}: expected {dx + 1} rows")
    for r_idx, row in enumerate(A):  # type: ignore[arg-type]
        require(
            isinstance(row, list) and len(row) == dy + 1 and all(type(c) is int for c in row),
            f"{name}: non-rectangular or non-int row {r_idx} (expected len {dy + 1})",
        )
    return A  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Pure-stdlib Exact Univariate & Bivariate Polynomial Algebra (Fraction)
# ---------------------------------------------------------------------------

def poly_add(a: list[F], b: list[F]) -> list[F]:
    n = max(len(a), len(b))
    out = [F(0)] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_sub(a: list[F], b: list[F]) -> list[F]:
    return poly_add(a, [-x for x in b])


def poly_mul(a: list[F], b: list[F]) -> list[F]:
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != 0:
            for j, y in enumerate(b):
                if y != 0:
                    out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_pow(a: list[F], n: int) -> list[F]:
    res = [F(1)]
    base = list(a)
    while n > 0:
        if n & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        n >>= 1
    return res


def poly_compose_affine(a: list[F], lo: F, hi: F) -> list[F]:
    lin = [lo, hi - lo]
    res = [F(0)]
    for c in reversed(a):
        res = poly_add(poly_mul(res, lin), [c])
    return res


def scaled_bernstein_1d(a: list[F], deg: int | None = None) -> list[F]:
    require(len(a) >= 1, "Empty polynomial in scaled_bernstein_1d")
    d = len(a) - 1 if deg is None else deg
    require(d >= len(a) - 1, f"scaled_bernstein_1d deg {d} < poly deg {len(a) - 1}")
    aa = list(a) + [F(0)] * (d + 1 - len(a))
    return [
        sum(F(math.comb(d - k, i - k)) * aa[k] for k in range(i + 1) if aa[k] != 0)
        for i in range(d + 1)
    ]


def bernstein_1d(a: list[F], deg: int | None = None) -> list[F]:
    d = len(a) - 1 if deg is None else deg
    sb = scaled_bernstein_1d(a, d)
    return [sb[i] / F(math.comb(d, i)) for i in range(d + 1)]


def scaled_bernstein_1d_int(a: list[int], deg: int | None = None) -> list[int]:
    require(isinstance(a, list) and len(a) >= 1 and all(type(c) is int for c in a), "Invalid int polynomial")
    d = len(a) - 1 if deg is None else deg
    require(type(d) is int and d >= len(a) - 1, f"scaled_bernstein_1d_int deg {d} < poly deg {len(a) - 1}")
    aa = list(a) + [0] * (d + 1 - len(a))
    return [
        sum(math.comb(d - k, i - k) * aa[k] for k in range(i + 1) if aa[k] != 0)
        for i in range(d + 1)
    ]


def scaled_bernstein_2d_int(A: list[list[int]]) -> list[list[int]]:
    require(isinstance(A, list) and len(A) >= 1 and isinstance(A[0], list) and len(A[0]) >= 1, "Empty 2D matrix")
    dx = len(A) - 1
    dy = len(A[0]) - 1
    require_matrix_shape(A, dx, dy, "scaled_bernstein_2d_int")
    B1 = [scaled_bernstein_1d_int(A[a], dy) for a in range(dx + 1)]
    out = [[0] * (dy + 1) for _ in range(dx + 1)]
    for q in range(dy + 1):
        col = scaled_bernstein_1d_int([B1[a][q] for a in range(dx + 1)], dx)
        for p in range(dx + 1):
            out[p][q] = col[p]
    return out


def bivar_add(A: dict[tuple[int, int], F], B: dict[tuple[int, int], F]) -> dict[tuple[int, int], F]:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, F(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def bivar_mul(A: dict[tuple[int, int], F], B: dict[tuple[int, int], F]) -> dict[tuple[int, int], F]:
    out: dict[tuple[int, int], F] = {}
    for (i1, j1), v1 in A.items():
        if v1 == 0:
            continue
        for (i2, j2), v2 in B.items():
            if v2 == 0:
                continue
            k = (i1 + i2, j1 + j2)
            out[k] = out.get(k, F(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def bivar_diff_u(A: dict[tuple[int, int], F]) -> dict[tuple[int, int], F]:
    return {(i - 1, j): v * F(i) for (i, j), v in A.items() if i >= 1 and v != 0}


def bivar_div_u(A: dict[tuple[int, int], F]) -> dict[tuple[int, int], F]:
    out: dict[tuple[int, int], F] = {}
    for (i, j), v in A.items():
        if v == 0:
            continue
        require(i >= 1, f"Non-zero constant term in u when dividing by u: {(i, j)}: {v}")
        out[(i - 1, j)] = v
    return out


def bivar_eval_u_at_1(A: dict[tuple[int, int], F]) -> dict[int, F]:
    """Evaluate a bivariate polynomial P(u, t) at u = 1, returning a univariate polynomial in t."""
    out: dict[int, F] = {}
    for (_, j), v in A.items():
        nv = out.get(j, F(0)) + v
        if nv == 0:
            out.pop(j, None)
        else:
            out[j] = nv
    return out


def affine_transform_2d(coeffs: dict[tuple[int, int], F], dx: int, dy: int,
                        x_lo: F, x_hi: F, y_lo: F, y_hi: F) -> list[list[F]]:
    def pow_table(lo: F, span: F, deg: int) -> list[list[F]]:
        tbl = [[F(1)]]
        lin = [lo, span]
        for _ in range(deg):
            tbl.append(poly_mul(tbl[-1], lin))
        return tbl
    px = pow_table(x_lo, x_hi - x_lo, dx)
    py = pow_table(y_lo, y_hi - y_lo, dy)
    A = [[F(0)] * (dy + 1) for _ in range(dx + 1)]
    for (i, j), c in coeffs.items():
        if c == 0:
            continue
        for a, ca in enumerate(px[i]):
            if ca == 0:
                continue
            cc = c * ca
            for b, cb in enumerate(py[j]):
                if cb != 0:
                    A[a][b] += cc * cb
    return A


def bernstein_2d_minmax(coeffs: dict[tuple[int, int], F], dx: int, dy: int,
                        x_lo: F, x_hi: F, y_lo: F, y_hi: F) -> tuple[F, F]:
    A = affine_transform_2d(coeffs, dx, dy, x_lo, x_hi, y_lo, y_hi)
    B1 = [bernstein_1d(A[a], dy) for a in range(dx + 1)]
    bmin = None
    bmax = None
    for q in range(dy + 1):
        col = bernstein_1d([B1[a][q] for a in range(dx + 1)], dx)
        for v in col:
            if bmin is None or v < bmin:
                bmin = v
            if bmax is None or v > bmax:
                bmax = v
    require(bmin is not None and bmax is not None, "Empty 2D Bernstein")
    return bmin, bmax  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Independent Pure-Stdlib Derivation of N_2(u, t) = (A_t^2 W_0 / u) * (1 - t u^2)^4
# ---------------------------------------------------------------------------

def derive_N2_from_fu(fu: list[F]) -> dict[tuple[int, int], F]:
    q_poly = {(0, 0): F(1), (2, 1): F(-1)}
    qp_poly = {(1, 1): F(-2)}

    def diff_rat(P: dict[tuple[int, int], F], k: int) -> tuple[dict[tuple[int, int], F], int]:
        t1 = bivar_mul(bivar_diff_u(P), q_poly)
        t2 = bivar_mul({key: F(-k) * v for key, v in P.items()}, qp_poly)
        return bivar_add(t1, t2), k + 1

    def apply_At(P: dict[tuple[int, int], F], k: int) -> tuple[dict[tuple[int, int], F], int]:
        require(k >= 1, "apply_At requires k >= 1")
        p1, k1 = diff_rat(P, k - 1)
        p1, k1 = diff_rat(p1, k1)
        P_div_u = bivar_div_u(P)
        m2 = bivar_mul({(0, 0): F(2), (2, 1): F(-5)}, P_div_u)
        p2, k2 = diff_rat(m2, k)
        require(k1 == k2, "denominator mismatch in apply_At")
        return bivar_add(p1, {key: -v for key, v in p2.items()}), k1

    fu_biv = {(i, 0): c for i, c in enumerate(fu) if c != 0}
    W0_num = bivar_mul(fu_biv, {(0, 0): F(2), (2, 1): F(-1)})
    W1_num, k1 = apply_At(W0_num, 2)
    W2_num, k2 = apply_At(W1_num, k1)
    require(k2 == 4, f"Expected k2=4, got {k2}")
    return bivar_div_u(W2_num)


def Q_geg_poly(J: int, D: int) -> list[F]:
    coeffs = []
    num, den = F(1), F(1)
    c_param = F(D - 2, 2)
    for k in range(J + 1):
        coeffs.append(num / den)
        num *= F(-J + k) * F(J + D - 3 + k)
        den *= (c_param + k) * F(k + 1)
    return coeffs


def R_J_poly(J: int, D: int = 5) -> list[F]:
    Q = Q_geg_poly(J, D)
    L = F(J * (J + D - 3), D - 2)
    rem = poly_sub(Q, [F(1) - 2 * L, 2 * L])

    def div_zm1(p: list[F]) -> list[F]:
        d = len(p) - 1
        if d <= 0:
            require(p[0] == 0, "Not divisible by (z-1)")
            return [F(0)]
        q = [F(0)] * d
        q[d - 1] = p[d]
        for k in range(d - 2, -1, -1):
            q[k] = p[k + 1] + q[k + 1]
        require(p[0] + q[0] == 0, "Nonzero remainder dividing by (z-1)")
        return q

    H = div_zm1(div_zm1(rem))
    return poly_add([F(2) - 2 * L, F(3) - 4 * L], poly_mul([F(2), F(-1)], H))


# ---------------------------------------------------------------------------
# Check 1: All-Spin Continuous-Mass D >= 5 Certificate
# ---------------------------------------------------------------------------

def verify_sharp_allspin_d5(pkg: dict) -> tuple[F, F, F]:
    R = parse_rat(pkg["R_cut"], "R_cut")
    teff_max = R * R
    fu = [parse_rat(c, f"fu[{i}]") for i, c in enumerate(pkg["fu_coeffs"])]
    bound = parse_rat(pkg["bound_exact"], "bound_exact")
    c_lead = parse_rat(pkg["c_lead"], "c_lead")
    require(R == F(24, 25), f"Unexpected R={R}")
    require(bound == F(578044175, 18450432), f"Unexpected bound={bound}")

    # 1. Exact moments & vanish-4 at u = 1
    def mu(m: int) -> F:
        return sum(c / F(r + m + 1) for r, c in enumerate(fu) if c != 0)

    require(2 * R * mu(0) == F(1), "g2 normalization != 1")
    require((R ** 3) * mu(2) == F(0), "g3 moment != 0")
    require((F(1) / R) * sum(c / F(r - 1) for r, c in enumerate(fu) if r >= 2) == bound, "grav bound mismatch")
    require(-4 * fu[3] == c_lead and c_lead > 0, "c_lead mismatch")
    require(fu[0] == 0 and fu[1] == 0, "f_u not O(u^2)")
    for k in range(4):
        val = sum(c * F(math.perm(i, k)) for i, c in enumerate(fu) if i >= k)
        require(val == 0, f"f_u^({k})(1) != 0")

    # Tight M_f upper bound via 32-subinterval Bernstein
    f_subs = []
    for s in range(32):
        alo, ahi = F(s, 32), F(s + 1, 32)
        Ms = max(abs(v) for v in bernstein_1d(poly_compose_affine(fu, alo, ahi)))
        f_subs.append((alo, ahi, Ms))

    def abs_mu_upper(m: int) -> F:
        return sum(Ms * (ahi ** (m + 1) - alo ** (m + 1)) / F(m + 1) for alo, ahi, Ms in f_subs)

    M_f = abs_mu_upper(0)
    require(M_f == parse_rat(pkg["M_f_tight"], "M_f_tight"), "M_f_tight mismatch")

    # 2. Exact -A(t_eff) >= 0 and B(t_eff) >= 0
    N_A = require_nonneg_int(pkg["negA"]["N_A"], "negA.N_A")
    sc_A = require_pos_int(pkg["negA"]["scale"], "negA.scale")
    pA_raw = [-(k + 4) * mu(4 + 2 * k) for k in range(N_A + 1)]
    pA_raw.append(-F(N_A + 5) / ((1 - teff_max) ** 2) * abs_mu_upper(4 + 2 * (N_A + 1)))
    pA_01 = poly_compose_affine(pA_raw, F(0), teff_max)
    pA_int = require_int_vec(pkg["negA"]["P_int"], len(pA_01), "negA.P_int")
    for k, c_int in enumerate(pA_int):
        require(F(c_int, sc_A) <= pA_01[k], f"negA floor violated at deg {k}")
    require(min(scaled_bernstein_1d_int(pA_int)) >= 0, "negA scaled Bernstein negative")

    N_B = require_nonneg_int(pkg["posB"]["N_B"], "posB.N_B")
    sc_B = require_pos_int(pkg["posB"]["scale"], "posB.scale")
    pB_raw = [F(0)] * (2 * N_B + 3)
    for k in range(N_B + 1):
        pB_raw[2 * k] = mu(6 + 4 * k)
    pB_raw[2 * N_B + 2] = -F(1) / (1 - teff_max ** 2) * abs_mu_upper(6 + 4 * (N_B + 1))
    pB_01 = poly_compose_affine(pB_raw, F(0), teff_max)
    pB_int = require_int_vec(pkg["posB"]["P_int"], len(pB_01), "posB.P_int")
    for k, c_int in enumerate(pB_int):
        require(F(c_int, sc_B) <= pB_01[k], f"posB floor violated at deg {k}")
    require(min(scaled_bernstein_1d_int(pB_int)) >= 0, "posB scaled Bernstein negative")

    # 3. Region I (pinned J0 = 38, all 19 low spins J = 0, 2, ..., 36)
    r3 = pkg["region3"]
    r2 = pkg["region2"]
    J0 = require_pos_int(r3["J0"], "region3.J0")
    b0_eff = require_pos_int(r2["b0_eff"], "region2.b0_eff")
    K_tr = require_pos_int(r3["K_tr"], "region3.K_tr")
    M_w = require_pos_int(r3["M_w"], "region3.M_w")
    require(J0 == 38 and J0 % 2 == 0, f"Expected pinned even J0=38, got {J0}")
    require(b0_eff == 27, f"Expected pinned b0_eff=27, got {b0_eff}")
    require(K_tr == 38 and M_w == 5, f"Expected pinned K_tr=38, M_w=5, got {K_tr}, {M_w}")
    require(len(pkg["region1"]) == J0 // 2, "Region I spin count mismatch")

    for idx, sp_item in enumerate(pkg["region1"]):
        J = require_nonneg_int(sp_item["J"], f"region1[{idx}].J")
        require(J == 2 * idx, f"Missing spin {2 * idx}")
        N_enc = require_nonneg_int(sp_item["N_enc"], f"region1[{idx}].N_enc")
        L = F(J * (J + 2), 3)
        R_p = R_J_poly(J, 5)
        two_p_t = [F(2), F(1)]
        lhs = poly_mul([R_p[k] * mu(2 * k) for k in range(len(R_p))], poly_pow(two_p_t, N_enc + 1))
        if L != 0:
            for k in range(N_enc + 1):
                mk = sum((F(-2) ** i) * math.comb(k, i) * mu(2 * i) for i in range(k + 1))
                lhs = poly_add(lhs, poly_mul([F(0)] * k + [-4 * L * mk], poly_pow(two_p_t, N_enc - k)))
            lhs = poly_add(lhs, [F(0)] * (N_enc + 1) + [-2 * L * M_f])
        P01 = poly_compose_affine(lhs, F(0), teff_max)
        ivs = sorted(sp_item["intervals"], key=lambda x: parse_rat(x["lo"], f"reg1 J={J} lo"))
        cur = F(0)
        for iv_idx, iv in enumerate(ivs):
            lo, hi = parse_rat(iv["lo"], f"reg1 J={J} iv={iv_idx} lo"), parse_rat(iv["hi"], f"reg1 J={J} iv={iv_idx} hi")
            require(lo == cur and lo < hi, f"Region I gap at J={J}")
            q = poly_compose_affine(P01, lo, hi)
            sc = require_pos_int(iv["scale"], f"reg1 J={J} iv={iv_idx} scale")
            q_int = require_int_vec(iv["P_int"], len(q), f"reg1 J={J} iv={iv_idx} P_int")
            deg_elev = require_nonneg_int(iv["deg_elev"], f"reg1 J={J} iv={iv_idx} deg_elev")
            require(deg_elev >= len(q_int) - 1, f"Region I deg_elev < deg at J={J}")
            for k, c_int in enumerate(q_int):
                require(F(c_int, sc) <= q[k], f"Region I floor violated at J={J}, deg={k}")
            sb = scaled_bernstein_1d_int(q_int, deg_elev)
            require(min(sb) >= 0, f"Region I Bernstein negative at J={J}")
            cur = hi
        require(cur == F(1), f"Region I did not cover [0,1] at J={J}")

    # 4. Region II (independently re-derive N_2(u, t) and check ALL 900 boxes + strict margin!)
    N2_derived = derive_N2_from_fu(fu)
    N2_cert: dict[tuple[int, int], F] = {}
    for entry in r2["N2_coeffs"]:
        require(isinstance(entry, list) and len(entry) == 4, "Malformed N2_coeffs entry")
        i = require_nonneg_int(entry[0], "N2.i")
        j = require_nonneg_int(entry[1], "N2.j")
        val = parse_rat([entry[2], entry[3]], f"N2({i},{j})")
        require((i, j) not in N2_cert, f"Duplicate N2 monomial {(i, j)}")
        N2_cert[(i, j)] = val
    require(N2_derived == N2_cert, "Derived N_2(u, t) does NOT match certificate N2_coeffs")
    du_N2 = max(i for i, _ in N2_derived)
    dt_N2 = max(j for _, j in N2_derived)

    cur_t = F(0)
    max_slice_ratio = F(0)
    for s_idx, sl in enumerate(r2["slices"]):
        t_lo = parse_rat(sl["t_lo"], f"reg2 slice {s_idx} t_lo")
        t_hi = parse_rat(sl["t_hi"], f"reg2 slice {s_idx} t_hi")
        require(t_lo == cur_t and t_lo < t_hi, f"Region II t-slice gap at {s_idx}")
        cur_u = F(0)
        acc = F(0)
        for b_idx, b in enumerate(sl["boxes"]):
            u_lo = parse_rat(b["u_lo"], f"reg2 s={s_idx} b={b_idx} u_lo")
            u_hi = parse_rat(b["u_hi"], f"reg2 s={s_idx} b={b_idx} u_hi")
            M_up = parse_rat(b["M_up"], f"reg2 s={s_idx} b={b_idx} M_up")
            d_bar = parse_rat(b["d_bar"], f"reg2 s={s_idx} b={b_idx} d_bar")
            require(u_lo == cur_u and u_lo < u_hi, f"Region II u-box gap at s={s_idx} b={b_idx}")
            require(M_up >= 0, f"Negative M_up at s={s_idx} b={b_idx}")
            bmin, bmax = bernstein_2d_minmax(N2_derived, du_N2, dt_N2, u_lo, u_hi, t_lo, t_hi)
            require(max(abs(bmin), abs(bmax)) <= M_up, f"Region II M_up violated on box [{u_lo},{u_hi}]x[{t_lo},{t_hi}]")
            base = F(1) - t_hi * u_hi * u_hi
            require(base > 0 and d_bar > 0 and d_bar * d_bar * (base ** 9) >= 1, "Region II d_bar check failed")
            acc += (u_hi - u_lo) * M_up * d_bar
            cur_u = u_hi
        require(cur_u == F(1), f"Region II slice {s_idx} did not reach u=1")
        ratio = acc / c_lead
        if ratio > max_slice_ratio:
            max_slice_ratio = ratio
        require(10000 * acc <= 265619 * c_lead, f"Region II slice {s_idx} exceeded strict 26.5619 * c_lead")
        require(acc <= F(b0_eff) * c_lead, f"Region II slice {s_idx} exceeded b0 * c_lead")
        cur_t = t_hi
    require(cur_t == teff_max, "Region II slices did not cover [0, R^2]")

    # 5. Region III (independently reconstruct Q_III(beta, t) - eps_III and check both 2D boxes!)
    beta_max = F(b0_eff * b0_eff, 4)
    t_max = beta_max / F((J0 + 1) ** 2)
    require(F(0) < t_max < F(1), f"Invalid Region III t_max={t_max}")
    require(parse_rat(r3["beta_max"], "r3.beta_max") == beta_max and parse_rat(r3["t_max"], "r3.t_max") == t_max,
            "Region III box domain mismatch")
    require((2 * K_tr + 2) * (2 * K_tr + 3) > b0_eff * b0_eff, "Region III Leibniz condition violated")
    require(K_tr <= J0, "K_tr > J0")

    prod_polys: list[list[F]] = [[F(1)]]
    for k in range(1, K_tr + 1):
        prev = prod_polys[-1]
        cur_p = [F(0)] * (k + 1)
        i2 = F(k * k)
        for r, c in enumerate(prev):
            cur_p[r] += c
            cur_p[r + 1] -= i2 * c
        prod_polys.append(cur_p)
    Q_III: dict[tuple[int, int], F] = {}
    for m in range(M_w + 1):
        for k in range(K_tr + 1):
            fac = F(m + 2) * F((-4) ** k, math.factorial(2 * k + 1)) * mu(2 * (m + k))
            for r, sr in enumerate(prod_polys[k]):
                if sr != 0:
                    key = (k - r, m + r)
                    Q_III[key] = Q_III.get(key, F(0)) + fac * sr
    err_ser = (F(2) / (1 - t_max) ** 2) * F((4 * beta_max) ** (K_tr + 1), math.factorial(2 * K_tr + 3)) * abs_mu_upper(2 * (K_tr + 1))
    err_wt = (F(M_w + 3) / (1 - t_max) ** 2) * (t_max ** (M_w + 1)) * abs_mu_upper(2 * (M_w + 1))
    eps_total = err_ser + err_wt
    require(eps_total < F(114, 10 ** 9), f"Region III eps_total >= 1.14e-7: {float(eps_total):.3e}")
    Q_III[(0, 0)] = Q_III.get((0, 0), F(0)) - eps_total
    dx_q = max(k[0] for k in Q_III)
    dy_q = max(k[1] for k in Q_III)

    sc3 = require_pos_int(r3["scale"], "region3.scale")
    cur_b = F(0)
    for b_idx, bx in enumerate(r3["boxes"]):
        blo, bhi = parse_rat(bx["blo"], f"r3 box {b_idx} blo"), parse_rat(bx["bhi"], f"r3 box {b_idx} bhi")
        tlo, thi = parse_rat(bx["tlo"], f"r3 box {b_idx} tlo"), parse_rat(bx["thi"], f"r3 box {b_idx} thi")
        require(blo == cur_b and blo < bhi and tlo == F(0) and thi == t_max, "Region III box tiling invalid")
        A_F = affine_transform_2d(Q_III, dx_q, dy_q, blo, bhi, tlo, thi)
        A_int = require_matrix_shape(bx["A_int"], dx_q, dy_q, f"r3 box {b_idx} A_int")
        for a in range(dx_q + 1):
            for b_i in range(dy_q + 1):
                require(F(A_int[a][b_i], sc3) <= A_F[a][b_i], f"Region III floor violated at ({a},{b_i})")
        sb2 = scaled_bernstein_2d_int(A_int)
        require(min(min(row) for row in sb2) >= 0, "Region III 2D Bernstein negative")
        cur_b = bhi
    require(cur_b == beta_max, "Region III boxes did not reach beta_max")
    return bound, max_slice_ratio, eps_total


# ---------------------------------------------------------------------------
# Check 2: Model IR-Regulated D = 4 Global PD Certificate
# ---------------------------------------------------------------------------

def verify_dim4_ir(pkg: dict) -> F:
    R = parse_rat(pkg["R_cut"], "D4 R_cut")
    teff_max = R * R
    require(R == F(9, 10), f"Unexpected D4 R={R}")

    lap_specs = pkg["lap_specs"]
    require(isinstance(lap_specs, list) and len(lap_specs) >= 1, "D4 lap_specs empty")
    n_lap = len(lap_specs)
    h0_ms = list(range(4, 23, 2))
    x_rat = [parse_rat(x, f"D4 x_rat[{i}]") for i, x in enumerate(pkg["x_rat"])]
    require(len(x_rat) == n_lap + len(h0_ms), f"D4 x_rat length {len(x_rat)} != {n_lap + len(h0_ms)}")

    # Verify Askey exponent admissibility AND weight nonnegativity!
    for idx, spec in enumerate(lap_specs):
        require(isinstance(spec, list) and len(spec) == 2 and type(spec[0]) is int and type(spec[1]) is int,
                f"Invalid lap_spec at {idx}")
        k, m = spec
        require(1 <= k <= 3 and m >= k + 2, f"Askey condition violated at {idx}: (k={k}, m={m})")
        require(x_rat[idx] >= 0, f"Negative Askey-Laplacian weight at {idx}: {x_rat[idx]}")

    # Reconstruct g_u and h0_u from x_rat!
    def poly_1mu_pow(m: int) -> list[F]:
        return [F(math.comb(m, j) * ((-1) ** j)) for j in range(m + 1)]

    def apply_euler(c: list[F], shifts: list[int]) -> list[F]:
        out = list(c)
        for a in shifts:
            out = [out[j] * F(a + j) for j in range(len(out))]
        return out

    g_u: list[F] = [F(0)]
    h0_u: list[F] = [F(0)]
    for idx, (k, m) in enumerate(lap_specs):
        if x_rat[idx] != 0:
            p = apply_euler(poly_1mu_pow(m), [3 + 2 * j for j in range(k)])
            g_u = poly_add(g_u, [x_rat[idx] * c for c in p])
    for j_idx, m in enumerate(h0_ms):
        w = x_rat[n_lap + j_idx]
        if w != 0:
            p = poly_1mu_pow(m)
            g_u = poly_add(g_u, [w * c for c in p])
            h0_u = poly_add(h0_u, [w * c for c in p])

    g_u_cert = [parse_rat(c, f"D4 g_u[{i}]") for i, c in enumerate(pkg["g_u"])]
    require(g_u == g_u_cert, "Reconstructed g_u mismatch")
    require(2 * (R ** 2) * sum(g_u[j] / F(j + 2) for j in range(len(g_u))) == F(1), "D4 g2 norm != 1")
    require((R ** 4) * sum(g_u[j] / F(j + 4) for j in range(len(g_u))) == F(0), "D4 g3 moment != 0")
    c1 = g_u[0]
    B4_poly = sum(g_u[j] / F(j) for j in range(1, len(g_u)))
    require(c1 == parse_rat(pkg["c1_exact"], "c1_exact") and B4_poly == parse_rat(pkg["B4_poly_exact"], "B4_poly_exact"),
            "D4 c1/B4 mismatch")

    # Independently derive U, U', U'', U''' and verify endpoint regularity U(1) = U'(1) = U''(1) = 0 identically in t!
    q_poly = {(0, 0): F(1), (2, 1): F(-1)}
    qp_poly = {(1, 1): F(-2)}

    def diff_rat(P: dict[tuple[int, int], F], k: int) -> tuple[dict[tuple[int, int], F], int]:
        t1 = bivar_mul(bivar_diff_u(P), q_poly)
        t2 = bivar_mul({key: F(-k) * v for key, v in P.items()}, qp_poly)
        return bivar_add(t1, t2), k + 1

    g_biv = {(i, 0): c for i, c in enumerate(g_u) if c != 0}
    h0_biv = {(i, 0): c for i, c in enumerate(h0_u) if c != 0}
    wt_num = {(2, 1): F(3, 2), (4, 2): F(-1)}
    U_num = bivar_add(bivar_mul(h0_biv, bivar_mul(q_poly, q_poly)), bivar_mul(wt_num, g_biv))
    U1, k1 = diff_rat(U_num, 2)
    U2, k2 = diff_rat(U1, k1)
    U3, k3 = diff_rat(U2, k2)
    require(bivar_eval_u_at_1(U_num) == {}, "Endpoint regularity failed: U_{4,t}(1) != 0")
    require(bivar_eval_u_at_1(U1) == {}, "Endpoint regularity failed: U'_{4,t}(1) != 0")
    require(bivar_eval_u_at_1(U2) == {}, "Endpoint regularity failed: U''_{4,t}(1) != 0")

    # P_3 = U2 * q - u * U3, divide identically by (1 - u) -> Q_3
    P3 = bivar_add(bivar_mul(U2, q_poly), bivar_mul({(1, 0): F(-1)}, U3))
    du_p3 = max(i for i, _ in P3)
    dt_p3 = max(j for _, j in P3)
    Q3: dict[tuple[int, int], F] = {}
    for j in range(dt_p3 + 1):
        col = [P3.get((i, j), F(0)) for i in range(du_p3 + 1)]
        acc = F(0)
        for i in range(du_p3):
            acc = col[i] + acc
            if acc != 0:
                Q3[(i, j)] = acc
        require(col[du_p3] + acc == 0, f"(1-u) did not divide P3 at t-deg {j}")

    du_q3 = require_nonneg_int(pkg["Q3_deg"][0], "Q3_deg[0]")
    dt_q3 = require_nonneg_int(pkg["Q3_deg"][1], "Q3_deg[1]")
    require(du_q3 == max(i for i, _ in Q3) and dt_q3 == max(j for _, j in Q3), "Q3 degree mismatch")
    sc = require_pos_int(pkg["Q3_scale"], "Q3_scale")

    rects: list[tuple[F, F, F, F]] = []
    tot_area = F(0)
    for idx, bx in enumerate(pkg["Q3_boxes"]):
        ulo = parse_rat(bx["ulo"], f"D4 box {idx} ulo")
        uhi = parse_rat(bx["uhi"], f"D4 box {idx} uhi")
        tlo = parse_rat(bx["tlo"], f"D4 box {idx} tlo")
        thi = parse_rat(bx["thi"], f"D4 box {idx} thi")
        require(F(0) <= ulo < uhi <= F(1) and F(0) <= tlo < thi <= teff_max, f"D4 box {idx} out of domain")
        rects.append((ulo, uhi, tlo, thi))
        tot_area += (uhi - ulo) * (thi - tlo)
        A_F = affine_transform_2d(Q3, du_q3, dt_q3, ulo, uhi, tlo, thi)
        A_int = require_matrix_shape(bx["A_int"], du_q3, dt_q3, f"D4 box {idx} A_int")
        for a in range(du_q3 + 1):
            for b_i in range(dt_q3 + 1):
                require(F(A_int[a][b_i], sc) <= A_F[a][b_i], f"D4 Q3 floor violated box {idx} ({a},{b_i})")
        sb2 = scaled_bernstein_2d_int(A_int)
        require(min(min(row) for row in sb2) >= 0, f"D4 Q3 2D Bernstein negative box {idx}")

    # Pairwise interior disjointness + exact total area = teff_max => exact tiling of [0, 1] x [0, 81/100]!
    for (ua, ub, ta, tb), (va, vb, sa, sb) in combinations(rects, 2):
        overlap = max(ua, va) < min(ub, vb) and max(ta, sa) < min(tb, sb)
        require(not overlap, "D4 Q3 boxes have overlapping interiors")
    require(tot_area == teff_max, f"D4 box total area {tot_area} != {teff_max}")

    # Independently reconstruct -A_4(t_eff) and B_4(t_eff) from g_u (f_4(Ru) = R u g_u(u))!
    fu4 = [F(0)] + list(g_u)

    def mu4(m: int) -> F:
        return sum(c / F(r + m + 1) for r, c in enumerate(fu4) if c != 0)

    f4_subs = []
    for s in range(32):
        alo, ahi = F(s, 32), F(s + 1, 32)
        Ms = max(abs(v) for v in bernstein_1d(poly_compose_affine(fu4, alo, ahi)))
        f4_subs.append((alo, ahi, Ms))

    def abs_mu4_upper(m: int) -> F:
        return sum(Ms * (ahi ** (m + 1) - alo ** (m + 1)) / F(m + 1) for alo, ahi, Ms in f4_subs)

    N_A4 = require_nonneg_int(pkg["negA"]["N_A"], "D4 negA.N_A")
    sc_A4 = require_pos_int(pkg["negA"]["scale"], "D4 negA.scale")
    pA4_raw = [-(k + 4) * mu4(4 + 2 * k) for k in range(N_A4 + 1)]
    pA4_raw.append(-F(N_A4 + 5) / ((1 - teff_max) ** 2) * abs_mu4_upper(4 + 2 * (N_A4 + 1)))
    pA4_01 = poly_compose_affine(pA4_raw, F(0), teff_max)
    pA4_int = require_int_vec(pkg["negA"]["P_int"], len(pA4_01), "D4 negA.P_int")
    for k, c_int in enumerate(pA4_int):
        require(F(c_int, sc_A4) <= pA4_01[k], f"D4 negA floor violated at deg {k}")
    require(min(scaled_bernstein_1d_int(pA4_int)) >= 0, "D4 negA Bernstein negative")

    N_B4 = require_nonneg_int(pkg["posB"]["N_B"], "D4 posB.N_B")
    sc_B4 = require_pos_int(pkg["posB"]["scale"], "D4 posB.scale")
    pB4_raw = [F(0)] * (2 * N_B4 + 3)
    for k in range(N_B4 + 1):
        pB4_raw[2 * k] = mu4(6 + 4 * k)
    pB4_raw[2 * N_B4 + 2] = -F(1) / (1 - teff_max ** 2) * abs_mu4_upper(6 + 4 * (N_B4 + 1))
    pB4_01 = poly_compose_affine(pB4_raw, F(0), teff_max)
    pB4_int = require_int_vec(pkg["posB"]["P_int"], len(pB4_01), "D4 posB.P_int")
    for k, c_int in enumerate(pB4_int):
        require(F(c_int, sc_B4) <= pB4_01[k], f"D4 posB floor violated at deg {k}")
    require(min(scaled_bernstein_1d_int(pB4_int)) >= 0, "D4 posB Bernstein negative")

    # Independently certify M_{r,-} + r_u(u) >= 0 on ALL u in [0, 1] via exact Bernstein!
    M_r_neg = parse_rat(pkg["M_r_neg_exact"], "M_r_neg_exact")
    require(M_r_neg >= 0, "M_r_neg must be nonnegative")
    H_u = [M_r_neg + g_u[1]] + list(g_u[2:])
    require(min(scaled_bernstein_1d(H_u)) >= 0, "Failed to certify M_{r,-} + r_u(u) >= 0 on [0, 1]")

    # Check e^9 > 8100 (ln 90 < 9/2) and exact pinned bound at mu = 1/100!
    e9 = sum(F(9 ** k, math.factorial(k)) for k in range(22))
    require(e9 > 8100, "e^9 Taylor bound failed")
    a = F(1, 90)
    b100 = c1 * F(9, 2) + B4_poly + c1 * a * a / 2 + 2 * M_r_neg * a
    pinned_b100 = F(6773377868108149447, 28311448964198400)
    require(b100 == parse_rat(pkg["bound_at_mu_1e_2_exact"], "bound_at_mu_1e_2_exact"), "D4 mu=1/100 JSON mismatch")
    require(b100 == pinned_b100 and b100 < 240, f"D4 mu=1/100 bound {b100} != pinned {pinned_b100}")
    return b100


# ---------------------------------------------------------------------------
# Check 3: Three-Way P_J^{(5)} Identity, Dimension Transfers & Global PD Baseline
# ---------------------------------------------------------------------------

def verify_three_way_P5() -> None:
    """Verify symbolically in exact Fraction that for all even J in {0, 2, ..., 38}:
      (a) Region I hypergeometric polynomial Q_J^{(5)}(z) = _2F_1(-J, J+2; 3/2; z),
      (b) Region II normalized Chebyshev U_J(1 - 2z) / (J + 1),
      (c) Region III finite product series sum_{k=0}^J ((-4)^k / (2k+1)!) prod_{i=1}^k ((J+1)^2 - i^2) z^k
    are IDENTICAL polynomials in z!
    """
    x_poly = [F(1), F(-2)]  # x = 1 - 2z
    # Build Chebyshev U_n(x) for n = 0..38 via exact recurrence U_0 = 1, U_1 = 2x, U_{n+1} = 2x U_n - U_{n-1}
    U: list[list[F]] = [[F(1)], poly_mul([F(2)], x_poly)]
    for n in range(1, 38):
        U.append(poly_sub(poly_mul(poly_mul([F(2)], x_poly), U[-1]), U[-2]))

    for J in range(0, 39, 2):
        # (a) Region I _2F_1
        p_hyp = Q_geg_poly(J, 5)
        # (b) Region II Chebyshev U_J / (J + 1)
        p_cheb = [c / F(J + 1) for c in U[J]]
        # (c) Region III finite series
        p_ser = []
        prod_val = 1
        for k in range(J + 1):
            if k >= 1:
                prod_val *= (J + 1) ** 2 - k ** 2
            p_ser.append(F(((-4) ** k) * prod_val, math.factorial(2 * k + 1)))
        require(p_hyp == p_cheb, f"P_{J}^(5) mismatch: _2F_1 vs U_J/(J+1)")
        require(p_hyp == p_ser, f"P_{J}^(5) mismatch: _2F_1 vs Region III series")


def verify_dimension_transfers() -> None:
    for D in (6, 7, 10):
        for J in (2, 4, 6, 8):
            Q_D = Q_geg_poly(J, D)
            basis = [Q_geg_poly(j5, 5) for j5 in range(0, J + 1, 2)]
            rem = list(Q_D)
            weights = [F(0)] * len(basis)
            for idx in range(len(basis) - 1, -1, -1):
                deg = 2 * idx
                w = rem[deg] / basis[idx][deg]
                weights[idx] = w
                rem = poly_sub(rem, [w * c for c in basis[idx]])
            require(all(c == 0 for c in rem), f"Transfer residual nonzero for D={D}, J={J}")
            require(all(w > 0 for w in weights), f"Non-positive transfer weight for D={D}, J={J}")
            require(sum(weights) == F(1), f"Transfer weights don't sum to 1 for D={D}, J={J}")
            L_D = F(J * (J + D - 3), D - 2)
            L_sum = sum(weights[r] * F((2 * r) * (2 * r + 2), 3) for r in range(len(weights)))
            require(L_D == L_sum, f"L_J transfer mismatch for D={D}, J={J}")


def verify_global_pd_baseline() -> None:
    """Verify exact closed-form arithmetic normalization constants C_K = (7/10)(K+2)(K+3)
    of the single-term Global PD baseline AND verify the exact Taylor expansion of
    W_{5,t}(p) = (2 - x)/(2(1 - x)^{5/2}) = (1/2)(1 - x)^{-3/2} + (1/2)(1 - x)^{-5/2}
    (whose first coefficients are 1, 2, 25/8, 35/8, 735/128, 231/32), while
    GlobalPDBaseline.lean kernel-checks the 768-interval PD certificate `checkGlobalPD`."""
    require(F(7, 10) * 50 * 51 == F(1785), "K=48 global PD constant != 1785")
    require(F(7, 10) * 66 * 67 == F(15477, 5), "K=64 global PD constant != 15477/5")
    # Exact binomial-series verification of (2 - x)/(2(1 - x)^{5/2}) = (1/2)(1-x)^{-3/2} + (1/2)(1-x)^{-5/2}
    def poch(a: F, j: int) -> F:
        p = F(1)
        for m in range(j):
            p *= (a + m)
        return p
    expected_w5 = [F(1), F(2), F(25, 8), F(35, 8), F(735, 128), F(231, 32)]
    for j, exp_c in enumerate(expected_w5):
        c_split = F(1, 2) * poch(F(3, 2), j) / F(math.factorial(j)) + F(1, 2) * poch(F(5, 2), j) / F(math.factorial(j))
        c_direct = poch(F(5, 2), j) / F(math.factorial(j)) - (F(1, 2) * poch(F(5, 2), j - 1) / F(math.factorial(j - 1)) if j >= 1 else F(0))
        require(c_split == exp_c and c_direct == exp_c, f"W_{{5,t}} Taylor coefficient mismatch at j={j}")


def verify_chmrsd_d5_lp_vertex() -> tuple[F, F]:
    """Exact-Fraction primal+dual LP verification of the 17 printed D=5 inequalities in
    CHMRSD arXiv:2102.08951 App. A.3, Table 3 (Table `eq:inequalitiesforfigure1`, lines 192-200):
    proves g_2 >= g_2* = -17.885654... > -17.89 (at g_3* = 127.2688...), and checks that
    the looser intersection at g_3 = 122.07, g_2 = -19.62 violates inequality #2."""
    # Each row is (c_g3, c_const) representing g_2 + c_g3 * g_3 + c_const >= 0
    ineqs = [
        (F(-1, 3), F("60.3086")),
        (F("0.0647867"), F("9.64034")),
        (F("0.0750150"), F("8.40592")),
        (F("0.0779037"), F("8.09643")),
        (F("0.0802745"), F("7.86165")),
        (F("0.0823523"), F("7.66918")),
        (F("0.0842715"), F("7.50180")),
        (F("0.0861338"), F("7.34848")),
        (F("0.0879254"), F("7.20921")),
        (F("0.0898265"), F("7.07029")),
        (F("0.0919903"), F("6.92264")),
        (F("0.0946037"), F("6.75833")),
        (F("0.0980028"), F("6.56596")),
        (F("0.112285"), F("5.90160")),
        (F("0.112297"), F("5.90112")),
        (F("0.112318"), F("5.90066")),
        (F("0.112362"), F("5.90107")),
    ]
    a1, b1 = ineqs[0]
    a2, b2 = ineqs[1]
    g3_star = (b1 - b2) / (a2 - a1)
    g2_star = -a1 * g3_star - b1
    # Primal feasibility: all 17 inequalities >= 0 at (g3_star, g2_star)
    for idx, (ai, bi) in enumerate(ineqs):
        require(g2_star + ai * g3_star + bi >= 0, f"CHMRSD D=5 vertex violates inequality #{idx + 1}")
    # Dual optimality: lam1*(g2 + a1*g3 + b1) + lam2*(g2 + a2*g3 + b2) = g2 - g2_star with lam1, lam2 > 0
    lam1 = a2 / (a2 - a1)
    lam2 = -a1 / (a2 - a1)
    require(lam1 > 0 and lam2 > 0 and lam1 + lam2 == 1, "CHMRSD D=5 dual multipliers invalid")
    require(lam1 * a1 + lam2 * a2 == 0 and lam1 * b1 + lam2 * b2 == -g2_star, "CHMRSD D=5 dual identity failed")
    require(F("-17.89") < g2_star < F("-17.88"), f"CHMRSD D=5 vertex out of expected range: {float(g2_star)}")
    # Confirm (-19.62 at g3 = 122.07) strictly violates inequality #2
    require(F("-19.62") + a2 * F("122.07") + b2 < 0, "Expected (-19.62, 122.07) to violate CHMRSD D=5 ineq #2")
    return g3_star, g2_star


# ---------------------------------------------------------------------------
# Check 4: Exact JSON <-> Lean Literal Identity Cross-Check
# ---------------------------------------------------------------------------

def _strip_lean_comments(src: str) -> str:
    out: list[str] = []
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


def _extract_lean_def_rhs(src: str, name: str) -> str:
    """Extract the full (possibly multi-line) RHS of top-level `def <name>` up to the next declaration."""
    pat = re.compile(r"^(def|theorem|structure|end\s+EftGrav4D)\b", flags=re.MULTILINE)
    matches = list(pat.finditer(src))
    target_re = re.compile(rf"^def\s+{re.escape(name)}\b")
    for idx, m in enumerate(matches):
        line_end = src.find("\n", m.start())
        first_line = src[m.start():] if line_end == -1 else src[m.start():line_end]
        if target_re.match(first_line):
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(src)
            body = src[m.start():end].strip()
            require(":=" in body, f"Malformed Lean definition `{name}`")
            rhs = body.split(":=", 1)[1].strip()
            rhs = re.sub(r"\s+", " ", rhs)
            rhs = re.sub(r"\[\s+", "[", rhs)
            rhs = re.sub(r"\s+\]", "]", rhs)
            rhs = re.sub(r"\s+,", ",", rhs)
            return rhs
    require(False, f"Missing Lean definition `{name}`")
    return ""


def _fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _fmt_poly2(A: list[list[int]]) -> str:
    return "[" + ", ".join(_fmt_int_list(row) for row in A) + "]"


def _fmt_Q(n: int, d: int) -> str:
    return f"⟨{n}, {d}⟩"


def verify_lean_sync(root: Path, d5_pkg: dict, d4_pkg: dict) -> None:
    sharp_path = root / "lean" / "EftGrav4D" / "SharpAllSpinD5.lean"
    dim4_path = root / "lean" / "EftGrav4D" / "Dim4IRBound.lean"
    require(sharp_path.is_file() and dim4_path.is_file(), "Lean certificate modules missing")
    sharp_src = _strip_lean_comments(sharp_path.read_text(encoding="utf-8"))
    dim4_src = _strip_lean_comments(dim4_path.read_text(encoding="utf-8"))
    require(not re.search(r"\b(sorry|admit|native_decide)\b", sharp_src), "Forbidden token in SharpAllSpinD5.lean")
    require(not re.search(r"\b(sorry|admit|native_decide)\b", dim4_src), "Forbidden token in Dim4IRBound.lean")
    require(_extract_lean_def_rhs(sharp_src, "sharpAllSpinBoundNum") == "578044175", "Lean sharpAllSpinBoundNum != 578044175")
    require(_extract_lean_def_rhs(sharp_src, "sharpAllSpinBoundDen") == "18450432", "Lean sharpAllSpinBoundDen != 18450432")
    require("structure SharpD5CompositionalInterface" in sharp_src and "sum_rule_scaled" in sharp_src, "SharpD5CompositionalInterface missing")
    require("structure Dim4ModelIRInterface" in dim4_src and "ir_integral_upper" in dim4_src, "Dim4ModelIRInterface missing")

    # SharpAllSpinD5.lean exact literal checks
    expected_fu = "[" + ", ".join(_fmt_Q(n, d) for n, d in d5_pkg["fu_coeffs"]) + "]"
    require(_extract_lean_def_rhs(sharp_src, "sharpFuCoeffs") == expected_fu, "Lean sharpFuCoeffs != JSON")
    require(_extract_lean_def_rhs(sharp_src, "sharpNegAPoly") == _fmt_int_list(d5_pkg["negA"]["P_int"]),
            "Lean sharpNegAPoly != JSON")
    require(_extract_lean_def_rhs(sharp_src, "sharpPosBPoly") == _fmt_int_list(d5_pkg["posB"]["P_int"]),
            "Lean sharpPosBPoly != JSON")

    for sp_item in d5_pkg["region1"]:
        J = sp_item["J"]
        ivs_sorted = sorted(sp_item["intervals"], key=lambda x: F(*x["lo"]))
        iv_strs = [
            f"⟨{_fmt_Q(*iv['lo'])}, {_fmt_Q(*iv['hi'])}, {iv['deg_elev'] - (len(iv['P_int']) - 1)}, {_fmt_int_list(iv['P_int'])}⟩"
            for iv in ivs_sorted
        ]
        require(_extract_lean_def_rhs(sharp_src, f"reg1Spins_J{J}") == "[" + ", ".join(iv_strs) + "]",
                f"Lean reg1Spins_J{J} != JSON")

    r2 = d5_pkg["region2"]
    for idx, sl in enumerate(r2["slices"]):
        b_strs = [
            f"⟨{_fmt_Q(*b['u_lo'])}, {_fmt_Q(*b['u_hi'])}, {_fmt_Q(*b['M_up'])}, {_fmt_Q(*b['d_bar'])}⟩"
            for b in sl["boxes"]
        ]
        exp_sl = f"⟨{_fmt_Q(*sl['t_lo'])}, {_fmt_Q(*sl['t_hi'])}, [" + ", ".join(b_strs) + "]⟩"
        require(_extract_lean_def_rhs(sharp_src, f"reg2Slice_{idx}") == exp_sl, f"Lean reg2Slice_{idx} != JSON")

    exp_n2 = "[" + ", ".join(f"({i}, {j}, {_fmt_Q(num, den)})" for i, j, num, den in r2["N2_coeffs"]) + "]"
    require(_extract_lean_def_rhs(sharp_src, "sharpN2PolyTerms") == exp_n2, "Lean sharpN2PolyTerms != JSON")

    for b_idx, bx in enumerate(d5_pkg["region3"]["boxes"]):
        require(_extract_lean_def_rhs(sharp_src, f"reg3BoxPoly_{b_idx}") == _fmt_poly2(bx["A_int"]),
                f"Lean reg3BoxPoly_{b_idx} != JSON")

    # Dim4IRBound.lean exact literal checks
    require(_extract_lean_def_rhs(dim4_src, "dim4C1") == _fmt_Q(*d4_pkg["c1_exact"]), "Lean dim4C1 != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4B4Poly") == _fmt_Q(*d4_pkg["B4_poly_exact"]), "Lean dim4B4Poly != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4MrNeg") == _fmt_Q(*d4_pkg["M_r_neg_exact"]), "Lean dim4MrNeg != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4BoundMu100") == _fmt_Q(*d4_pkg["bound_at_mu_1e_2_exact"]),
            "Lean dim4BoundMu100 != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4BoundExactNum") == str(d4_pkg["bound_at_mu_1e_2_exact"][0]),
            "Lean dim4BoundExactNum != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4BoundExactDen") == str(d4_pkg["bound_at_mu_1e_2_exact"][1]),
            "Lean dim4BoundExactDen != JSON")

    exp_specs = "[" + ", ".join(f"({k}, {m})" for k, m in d4_pkg["lap_specs"]) + "]"
    require(_extract_lean_def_rhs(dim4_src, "dim4LapSpecs") == exp_specs, "Lean dim4LapSpecs != JSON")
    exp_w = "[" + ", ".join(_fmt_Q(*d4_pkg["x_rat"][i]) for i in range(len(d4_pkg["lap_specs"]))) + "]"
    require(_extract_lean_def_rhs(dim4_src, "dim4LapWeights") == exp_w, "Lean dim4LapWeights != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4NegAPoly") == _fmt_int_list(d4_pkg["negA"]["P_int"]),
            "Lean dim4NegAPoly != JSON")
    require(_extract_lean_def_rhs(dim4_src, "dim4PosBPoly") == _fmt_int_list(d4_pkg["posB"]["P_int"]),
            "Lean dim4PosBPoly != JSON")

    # Check dim4MrNegPoly exact match with cleared-denominator H(u) = M_{r,-} + r_u(u)
    gu = [F(n, d) for n, d in d4_pkg["g_u"]]
    M_r_neg = F(*d4_pkg["M_r_neg_exact"])
    H_F = [M_r_neg + gu[1]] + gu[2:]
    lcm_H = 1
    for c in H_F:
        lcm_H = math.lcm(lcm_H, c.denominator)
    H_int = [int(c * lcm_H) for c in H_F]
    require(_extract_lean_def_rhs(dim4_src, "dim4MrNegScale") == str(lcm_H), "Lean dim4MrNegScale != derived")
    require(_extract_lean_def_rhs(dim4_src, "dim4MrNegPoly") == _fmt_int_list(H_int), "Lean dim4MrNegPoly != derived")

    exp_rects = []
    for idx, bx in enumerate(d4_pkg["Q3_boxes"]):
        require(_extract_lean_def_rhs(dim4_src, f"dim4Q3Box_{idx}") == _fmt_poly2(bx["A_int"]),
                f"Lean dim4Q3Box_{idx} != JSON")
        exp_rects.append(f"({_fmt_Q(*bx['ulo'])}, {_fmt_Q(*bx['uhi'])}, {_fmt_Q(*bx['tlo'])}, {_fmt_Q(*bx['thi'])})")
    require(_extract_lean_def_rhs(dim4_src, "dim4BoxRects") == "[" + ", ".join(exp_rects) + "]",
            "Lean dim4BoxRects != JSON")


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    cert_dir = root / "certs"
    d5_pkg = load_json_strict(cert_dir / "lean_pkg_sharp_D5.json")
    d4_pkg = load_json_strict(cert_dir / "lean_pkg_dim4_ir.json")

    bound_d5, max_ratio, eps_iii = verify_sharp_allspin_d5(d5_pkg)
    print(f"[PASS] 1/5 D>=5 All-Spin Certificate: g2 M^2/(8 pi G) >= -{bound_d5} ({-float(bound_d5):.6f}); "
          f"max slice rho/c_lead = {float(max_ratio):.5f} <= 26.5619 < 27; eps_III = {float(eps_iii):.3e} < 1.14e-7")

    b100 = verify_dim4_ir(d4_pkg)
    print(f"[PASS] 2/5 Model D=4 IR-Regulated PD Certificate: mu_IR/M=1/100 bound = -{b100} ({-float(b100):.6f}) > -240 "
          f"(Askey specs, endpoint U=U'=U''=0, 18 disjoint boxes, -A_4, B_4, M_{{r,-}}+r_u >= 0 verified)")

    verify_three_way_P5()
    verify_dimension_transfers()
    verify_global_pd_baseline()
    print("[PASS] 3/5 Symbolic Identities: 3-way P_J^(5) (J=0..38), 12 Gegenbauer transfers (D=6,7,10), K=48/64 baseline")

    verify_lean_sync(root, d5_pkg, d4_pkg)
    print("[PASS] 4/5 Exact JSON <-> Lean Literal Identity Cross-Check (SharpAllSpinD5.lean & Dim4IRBound.lean)")

    print("[PASS] 5/5 Zero-dependency stdlib verification complete (python3 -B -O safe; analytic/physical bridge external)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
