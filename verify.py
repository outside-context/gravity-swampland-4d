#!/usr/bin/env python3
"""
Unified Independent Zero-Dependency Python 3 Exact-Rational Verifier
for Unbounded-Spin Gravitational & Einstein-Maxwell Positivity Certificates.

Verifies all 8 exact-rational JSON certificates and their comment-stripped, declaration-level
JSON <-> Lean synchronization across all 8 JSON-backed modules of `lean/EftGrav4D/`:
  [Track I]   All-D >= 5 Scalar-Graviton (`lean_pkg_sharp_D5.json` <-> `SharpAllSpinD5.lean`),
              Auxiliary Global PD Baseline (`GlobalPDBaseline.lean` normalization & W_{5,t} check),
              and Auxiliary D = 4 Model IR-Regulated PD (`lean_pkg_dim4_ir.json` <-> `Dim4IRBound.lean`).
  [Track II]  Pure 4D Einstein Gravity R^3 (`cert_pure_grav_r3.json` <-> `PureGravR3.lean`),
              Mixed & Pure R^4 (`cert_pure_grav_r4.json` <-> `PureGravR4.lean`),
              BKZ/CLPS D^4 R^4 all-spin factorizations (`AnalyticCore4D.lean`), and
              Physical 4D Flat-Space Scalar-Graviton (`cert_scalar_4d_flat.json` <-> `Scalar4DFlat.lean`).
  [Track III] 4D Einstein-Maxwell beta-independent F^4 (`cert_em_globalwgc.json` <-> `EMGlobalWGC.lean`),
              Mixed F^4-F^2W (`cert_em_mixedwgc.json` <-> `EMMixedWGC.lean`),
              F^2W upper bound (`cert_em_f2wcausality.json` <-> `EMF2WCausality.lean`),
              plus the 7-model HMRV Table 3 partial-UV sanity suite,
              exact-Fraction HMRV Table 2 audit, and complete directed-rounding corollary audit.

ZERO external packages (strictly Python 3 stdlib).
ZERO bare `assert` statements (100% safe under `python3 -B -O verify.py`).
ZERO floating-point comparisons in any certification gate.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from verifiers import d5_swampland, einstein_4d, em_4d  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"DIRECTED-ROUNDING CHECK FAILED: {msg}")


def _ln_pos_bracket(x: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    r"""Exact rational bracket lo <= ln(x) <= hi for x in (0, 1] (strict for x < 1; both 0 at x = 1)
    via y = (1-x)/(1+x) in [0, 1): ln(x) = -2 * sum_{k=0}^\infty y^(2k+1) / (2k+1)."""
    _req(Fraction(0) < x <= Fraction(1), f"ln bracket expects x in (0,1], got {x}")
    y = (Fraction(1) - x) / (Fraction(1) + x)
    y2 = y * y
    s = Fraction(0)
    yp = y
    for k in range(terms):
        s += yp / Fraction(2 * k + 1)
        yp *= y2
    rem = yp / (Fraction(2 * terms + 1) * (Fraction(1) - y2))
    return Fraction(-2) * (s + rem), Fraction(-2) * s


def verify_directed_decimal_corollaries(
    bound_d5: Fraction,
    b100: Fraction,
    cert_dir: Path,
    t2_meta: dict,
    c_glob: dict,
    c_mix: dict,
    c_f2w: dict,
) -> None:
    """Exact-Fraction verification that EVERY directed decimal inequality, M*b_max floor,
    derived eps_max ceiling, delta_A ceiling, and HMRV rounding bound published in
    paper/main.tex is a mathematically safe consequence of the exact-rational certificates."""
    fr = em_4d.parse_rat
    r3, meta_r3 = t2_meta["r3"]
    r4, meta_r4 = t2_meta["r4"]
    sc, meta_sc = t2_meta["sc"]

    # 1. D >= 5 sharp & auxiliary D = 4 model IR
    _req(bound_d5 <= Fraction("31.3296"), "D>=5: 578044175/18450432 <= 31.3296")
    _req(b100 <= Fraction("239.2452"), "D=4 model IR: b100 <= 239.2452")

    # 2. Pure 4D R^3 (both ln(M/p_min) and ln(M b_max)) + C_pole <= 124 + eps_max >= 1.32e-3 + floor 43.65
    A_r3, B_r3, c3_r3 = fr(r3["A_exact"]), fr(r3["B_M_exact"]), fr(r3["c_imp_cubed"])
    _req(A_r3 <= Fraction("37.8049") and B_r3 >= Fraction("62.7671"), "PureGravR3 directed decimal")
    ln_c3_r3_lo, _ = _ln_pos_bracket(c3_r3)
    B_bmax_r3_lo = B_r3 + Fraction(1, 2) * A_r3 * ln_c3_r3_lo
    _req(Fraction(3, 2) * A_r3 <= Fraction("56.7073") and B_bmax_r3_lo >= Fraction("26.2602"),
         "PureGravR3 ln(M b_max) directed decimal")
    _req(meta_r3["C_pole_int"] <= 124, "PureGravR3 C_pole_int <= 124")
    _req(meta_r3["eps_max_lo"] >= Fraction("0.00132"), "PureGravR3 derived eps_max < 1.32e-3")
    _req((Fraction("43.65") ** 3) * (Fraction("0.00132") ** 2) <= c3_r3, "PureGravR3 M*b_max >= 43.65 floor")

    # 3. Pure 4D R^4 + R^3 (both ln(M/p_min) and ln(M b_max)) + C_pole <= 21 + eps_max >= 1.11e-3 + floor 51.67
    A_r4, B_r4, g3_r4, c3_r4 = fr(r4["A_exact"]), fr(r4["B_M_exact"]), fr(r4["g3_neg_coeff"]), fr(r4["c_imp_cubed"])
    _req(A_r4 <= Fraction("15.7950") and B_r4 >= Fraction("20.9402") and g3_r4 >= Fraction("0.03878"), "PureGravR4 directed decimal")
    ln_c3_r4_lo, _ = _ln_pos_bracket(c3_r4)
    B_bmax_r4_lo = B_r4 + Fraction(1, 2) * A_r4 * ln_c3_r4_lo
    _req(Fraction(3, 2) * A_r4 <= Fraction("23.6925") and B_bmax_r4_lo >= Fraction("6.9491"),
         "PureGravR4 ln(M b_max) directed decimal")
    _req(meta_r4["C_pole_int"] <= 21, "PureGravR4 C_pole_int <= 21")
    _req(meta_r4["eps_max_lo"] >= Fraction("0.00111"), "PureGravR4 derived eps_max < 1.11e-3")
    _req((Fraction("51.67") ** 3) * (Fraction("0.00111") ** 2) <= c3_r4, "PureGravR4 M*b_max >= 51.67 floor")

    # 4. Physical 4D flat scalar (both ln(M/p_min) and ln(M b_max)) + C_pole <= 79 + eps_max >= 6.60e-5 + floor 486.84
    A_sc, B_sc, c3_sc = fr(sc["A_exact"]), fr(sc["B_M_exact"]), fr(sc["c_imp_cubed"])
    _req(A_sc <= Fraction("26.6245") and B_sc >= Fraction("54.5846"), "Scalar4DFlat ln(M/p_min) directed decimal")
    ln_c3_lo, _ = _ln_pos_bracket(c3_sc)
    B_bmax_sc_lo = B_sc + Fraction(1, 2) * A_sc * ln_c3_lo
    _req(Fraction(3, 2) * A_sc <= Fraction("39.9367") and B_bmax_sc_lo >= Fraction("45.4272"), "Scalar4DFlat ln(M b_max) directed decimal")
    _req(meta_sc["C_pole_int"] <= 79, "Scalar4DFlat C_pole_int <= 79")
    _req(meta_sc["eps_max_lo"] >= Fraction("0.000066"), "Scalar4DFlat derived eps_max < 6.60e-5")
    _req((Fraction("486.84") ** 3) * (Fraction("0.000066") ** 2) <= c3_sc, "Scalar4DFlat M*b_max >= 486.84 floor")

    # 5. EMGlobalWGC, EMMixedWGC, EMF2WCausality (both ln(M/p_min) and ln(M b_max) directed decimals + C_pole + eps_max + M*b_max floors + delta_A ceilings)
    A_g, B_g, c3_g = fr(c_glob["A_exact"]), fr(c_glob["B_M_exact"]), fr(c_glob["cutoff"]["c_imp_cubed"])
    _req(A_g <= Fraction("33.6691") and B_g >= Fraction("65.0050"), "EMGlobalWGC directed decimal")
    ln_c3_g_lo, _ = _ln_pos_bracket(c3_g)
    B_bmax_g_lo = B_g + Fraction(1, 2) * A_g * ln_c3_g_lo
    _req(Fraction(3, 2) * A_g <= Fraction("50.5037") and B_bmax_g_lo >= Fraction("59.9156"),
         "EMGlobalWGC ln(M b_max) directed decimal")
    _req(c_glob["C_pole_int"] <= 121, "EMGlobalWGC C_pole_int <= 121")
    _req(c_glob["_derived"]["eps_max_lo"] >= Fraction("0.000021") and c_glob["_derived"]["mb_floor_rat"] >= Fraction("1187.83"),
         "EMGlobalWGC derived eps_max / M*b_max floor")
    _req(c_glob["_derived"]["delta_A_max"] <= Fraction(743, 10**11), "EMGlobalWGC delta_A(eps_max) <= 7.43e-9")

    A_m, B_m, kap, c3_m = fr(c_mix["A_exact"]), fr(c_mix["B_M_exact"]), fr(c_mix["L1_4p2"]), fr(c_mix["cutoff"]["c_imp_cubed"])
    _req(A_m <= Fraction("12.8064") and B_m >= Fraction("17.9551") and kap <= Fraction("0.6401"), "EMMixedWGC directed decimal")
    ln_c3_m_lo, _ = _ln_pos_bracket(c3_m)
    B_bmax_m_lo = B_m + Fraction(1, 2) * A_m * ln_c3_m_lo
    _req(Fraction(3, 2) * A_m <= Fraction("19.2095") and B_bmax_m_lo >= Fraction("9.9531"),
         "EMMixedWGC ln(M b_max) directed decimal")
    _req(c_mix["C_pole_int"] <= 18, "EMMixedWGC C_pole_int <= 18")
    _req(c_mix["_derived"]["eps_max_lo"] >= Fraction("0.000070") and c_mix["_derived"]["mb_floor_rat"] >= Fraction("388.17"),
         "EMMixedWGC derived eps_max / M*b_max floor")
    _req(c_mix["_derived"]["delta_A_max"] <= Fraction(314, 10**10), "EMMixedWGC delta_A(eps_max) <= 3.14e-8")

    A_f, B_f, lam_f, c3_f = fr(c_f2w["A_exact"]), fr(c_f2w["B_M_exact"]), fr(c_f2w["L1_1"]), fr(c_f2w["cutoff"]["c_imp_cubed"])
    _req(lam_f == Fraction(1, 3) and A_f <= Fraction("46.9070") and B_f >= Fraction("96.0137"), "EMF2WCausality directed decimal")
    ln_c3_f_lo, _ = _ln_pos_bracket(c3_f)
    B_bmax_f_lo = B_f + Fraction(1, 2) * A_f * ln_c3_f_lo
    _req(Fraction(3, 2) * A_f <= Fraction("70.3605") and B_bmax_f_lo >= Fraction("83.4803"),
         "EMF2WCausality ln(M b_max) directed decimal")
    _req(c_f2w["C_pole_int"] <= 133, "EMF2WCausality C_pole_int <= 133")
    _req(c_f2w["_derived"]["eps_max_lo"] >= Fraction("0.000021") and c_f2w["_derived"]["mb_floor_rat"] >= Fraction("1099.40"),
         "EMF2WCausality derived eps_max / M*b_max floor")
    _req(c_f2w["_derived"]["delta_A_max"] <= Fraction(104, 10**10), "EMF2WCausality delta_A(eps_max) <= 1.04e-8")

    # 6. HMRV Table 2 rounding bounds
    dA_r = Fraction(5, 10**5) * (Fraction(2, 140) + Fraction(2, 280) + Fraction(2, 504))
    dB_r = Fraction(5, 10**5) * (Fraction(1, 504) + Fraction(1, 840) + Fraction(1, 1320))
    dF2_r = Fraction(5, 10**5) * Fraction(7, 420)
    _req(dA_r <= Fraction(127, 10**8) and dB_r <= Fraction(197, 10**9) and dF2_r <= Fraction(834, 10**9),
         "HMRV Table 2 rounding bounds")

    print("  [PASS] Directed-Rounding Corollary Audit: all headline ln(M/p_min) & all 6 ln(M b_max) decimal inequalities, all 6 derived eps_max & M*b_max floors, all 3 EM delta_A ceilings, and HMRV rounding bounds verified strictly safe in exact Fraction arithmetic.")


def verify_all(root: Path | None = None) -> int:
    base = ROOT if root is None else Path(root).resolve()
    cert_dir = base / "certs"
    lean_mod_dir = base / "lean" / "EftGrav4D"

    print("=" * 74)
    print("UNIFIED EXACT-RATIONAL VERIFIER: ALL-D >= 5 & 4D GRAVITY / EINSTEIN-MAXWELL")
    print("=" * 74)

    # Track I: All-D >= 5 scalar-graviton + auxiliary Global PD & D=4 model IR + CHMRSD D=5 LP vertex
    print("\n--- [TRACK I] All-D >= 5 Scalar-Graviton & Auxiliary PD Baselines ---")
    d5_pkg = d5_swampland.load_json_strict(cert_dir / "lean_pkg_sharp_D5.json")
    d4_pkg = d5_swampland.load_json_strict(cert_dir / "lean_pkg_dim4_ir.json")
    bound_d5, max_ratio, eps_iii = d5_swampland.verify_sharp_allspin_d5(d5_pkg)
    print(f"  [PASS] D>=5 All-Spin: g2 M^2/(8pi G_N) >= -{bound_d5} ({-float(bound_d5):.6f}); "
          f"max slice rho/c_lead={float(max_ratio):.5f} < 27; eps_III={float(eps_iii):.3e}")
    b100 = d5_swampland.verify_dim4_ir(d4_pkg)
    print(f"  [PASS] Auxiliary D=4 Model IR PD: mu_IR/M=1/100 bound = -{b100} ({-float(b100):.6f}) > -240")
    d5_swampland.verify_three_way_P5()
    d5_swampland.verify_dimension_transfers()
    d5_swampland.verify_global_pd_baseline()
    g3_ch, g2_ch = d5_swampland.verify_chmrsd_d5_lp_vertex()
    print(f"  [PASS] Symbolic Identities & CHMRSD D=5 LP Vertex: 3-way P_J^(5) (J=0..38), 12 transfers, K=48/64 constants, exact D=5 LP min (g3={float(g3_ch):.4f}, g2={float(g2_ch):.4f})")
    d5_swampland.verify_lean_sync(base, d5_pkg, d4_pkg)
    print("  [PASS] Comment-Stripped JSON <-> Lean Sync (SharpAllSpinD5.lean & Dim4IRBound.lean)")

    # Track II: Pure 4D Einstein R^3, R^4, BKZ D^4R^4, Physical 4D Scalar-Graviton
    print("\n--- [TRACK II] Pure 4D Einstein R^3/R^4/D^4R^4 & Physical 4D Scalar ---")
    t2_meta = einstein_4d.verify_all(cert_dir=str(cert_dir), lean_mod_dir=str(lean_mod_dir))

    # Track III: 4D Einstein-Maxwell (beta-independent F^4, Mixed F^4-F^2W, F^2W) + UV/Table-2
    print("\n--- [TRACK III] 4D Einstein-Maxwell F^4 / F^2W & HMRV Table 2 Audit ---")
    em_4d.CERT_DIR = str(cert_dir)
    em_4d.LEAN_DIR = str(lean_mod_dir)
    c_glob = em_4d.verify_em_certificate("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob", "1/3", "g2_global")
    c_mix = em_4d.verify_em_certificate("cert_em_mixedwgc.json", "EMMixedWGC", "emMix", "2/3", "g2_beta0")
    c_f2w = em_4d.verify_em_certificate("cert_em_f2wcausality.json", "EMF2WCausality", "emF2W", "3/3", "beta2_ray")
    em_4d.verify_uv_completions_and_hmrv_table2({"glob": c_glob, "mix": c_mix, "f2w": c_f2w})
    verify_directed_decimal_corollaries(bound_d5, b100, cert_dir, t2_meta, c_glob, c_mix, c_f2w)

    print("\n" + "=" * 74)
    print("ALL 8 JSON CERTIFICATES + ALL 8 JSON-BACKED LEAN MODULES STRUCTURALLY SYNCED + DIRECTED ROUNDING & UV/TABLE-2 AUDIT VERIFIED!")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    sys.exit(verify_all())
