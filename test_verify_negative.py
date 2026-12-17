#!/usr/bin/env python3
"""
Unified Targeted Adversarial Negative-Mutation Test Suite for `verify.py` (38 distinct attacks).

Exercises 38 corruption attacks across all three tracks (all-D >= 5, auxiliary D = 4 IR baseline,
pure 4D Einstein R^3/R^4/D^4R^4, physical 4D flat-space scalar, and 4D Einstein-Maxwell F^4 / F^2W
bounds, plus negative-scale, malformed-rational, Region-II, cutoff, endpoint-vanishing,
directed-rounding including ln(M b_max), HMRV Table-2, strict-JSON, and declaration-level JSON <-> Lean sync attacks),
asserting via `expected_substr` on EVERY SINGLE TEST that the intended validation gate fires
(38/38 targeted rejections, ZERO false accepts, ZERO bare `assert`s, safe under
`python3 -B -O test_verify_negative.py`).
"""
from __future__ import annotations

import copy
import json
import shutil
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT_DIR = ROOT / "certs"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from verifiers import d5_swampland, einstein_4d, em_4d  # noqa: E402


def expect_reject(label: str, fn, expected_substr: str) -> bool:
    try:
        fn()
    except (RuntimeError, ValueError, ZeroDivisionError) as exc:
        msg = str(exc)
        if expected_substr not in msg:
            print(f"  [FAIL - WRONG GATE!] {label}: expected `{expected_substr}`, got: {msg[:115]}")
            return False
        print(f"  [REJECT OK] {label}: {msg[:115]}")
        return True
    print(f"  [FAIL - UNEXPECTED PASS!] {label}")
    return False


def run_temp_mutation(label: str, cert_file: str | None, mutator, target_fn, expected_substr: str) -> bool:
    with tempfile.TemporaryDirectory(prefix="verify_neg_") as tmp:
        tmp_path = Path(tmp)
        cdir = tmp_path / "certs"
        ldir = tmp_path / "lean" / "EftGrav4D"
        shutil.copytree(ROOT / "certs", cdir)
        shutil.copytree(ROOT / "lean" / "EftGrav4D", ldir)
        if cert_file is not None:
            p = cdir / cert_file
            data = json.loads(p.read_text(encoding="utf-8"))
            mutator(data)
            p.write_text(json.dumps(data), encoding="utf-8")
        else:
            mutator(ldir)
        return expect_reject(label, lambda: target_fn(tmp_path, cdir, ldir), expected_substr)


def main() -> int:
    d5_orig = json.loads((ROOT / "certs" / "lean_pkg_sharp_D5.json").read_text(encoding="utf-8"))
    d4_orig = json.loads((ROOT / "certs" / "lean_pkg_dim4_ir.json").read_text(encoding="utf-8"))
    results: list[bool] = []

    print("Running 38 targeted adversarial negative-mutation tests across all 3 tracks...")

    # --- Track I: All-D >= 5 & Auxiliary D=4 Model IR (9 attacks) ---
    p = copy.deepcopy(d5_orig)
    p["region1"][0]["intervals"][0]["scale"] = -1
    results.append(expect_reject("01_D5_neg_reg1_scale", lambda p=p: d5_swampland.verify_sharp_allspin_d5(p),
                                 "scale must be a positive integer"))

    p = copy.deepcopy(d5_orig)
    p["region3"]["scale"] = -1
    results.append(expect_reject("02_D5_neg_reg3_scale", lambda p=p: d5_swampland.verify_sharp_allspin_d5(p),
                                 "region3.scale must be a positive integer"))

    p = copy.deepcopy(d5_orig)
    p["region3"]["boxes"][0]["A_int"][0].append(0)
    results.append(expect_reject("03_D5_ragged_2d_matrix", lambda p=p: d5_swampland.verify_sharp_allspin_d5(p),
                                 "non-rectangular or non-int row 0"))

    p = copy.deepcopy(d5_orig)
    p["region3"]["J0"] = 39
    results.append(expect_reject("04_D5_odd_J0_spin_gap", lambda p=p: d5_swampland.verify_sharp_allspin_d5(p),
                                 "Expected pinned even J0=38"))

    p = copy.deepcopy(d5_orig)
    p["R_cut"] = [24, 0]
    results.append(expect_reject("05_D5_zero_denominator", lambda p=p: d5_swampland.verify_sharp_allspin_d5(p),
                                 "Invalid rational pair for R_cut"))

    p4 = copy.deepcopy(d4_orig)
    p4["Q3_scale"] = -1
    results.append(expect_reject("06_D4Model_neg_Q3_scale", lambda p4=p4: d5_swampland.verify_dim4_ir(p4),
                                 "Q3_scale must be a positive integer"))

    p4 = copy.deepcopy(d4_orig)
    p4["M_r_neg_exact"] = [-1, 1]
    results.append(expect_reject("07_D4Model_neg_Mr_neg", lambda p4=p4: d5_swampland.verify_dim4_ir(p4),
                                 "M_r_neg must be nonnegative"))

    def m_d5_lean_sync(ldir: Path):
        p_lean = ldir / "SharpAllSpinD5.lean"
        txt = p_lean.read_text(encoding="utf-8")
        p_lean.write_text(txt.replace("3248981", "3248982", 1), encoding="utf-8")
    results.append(run_temp_mutation(
        "08_D5_lean_sync_tamper", None, m_d5_lean_sync,
        lambda root, cdir, ldir: d5_swampland.verify_lean_sync(root, d5_orig, d4_orig),
        expected_substr="sharpFuCoeffs != JSON"
    ))

    p09 = copy.deepcopy(d5_orig)
    p09["region2"]["slices"][0]["boxes"][0]["M_up"] = [1, 10**9]
    results.append(expect_reject(
        "09_D5_reg2_Mup_tamper", lambda p09=p09: d5_swampland.verify_sharp_allspin_d5(p09),
        "Region II M_up violated"
    ))

    # --- Track II: Pure 4D Einstein R^3, R^4, Physical 4D Scalar (9 attacks) ---
    def call_e4d(fn_name: str, arg=None):
        def _run(root, cdir, ldir):
            einstein_4d.CERT_DIR = str(cdir)
            einstein_4d.LEAN_MOD_DIR = str(ldir)
            fn = getattr(einstein_4d, fn_name)
            return fn() if arg is None else fn(arg)
        return _run

    results.append(run_temp_mutation(
        "10_R3_negative_scale", "cert_pure_grav_r3.json",
        lambda d: d["mat0_cert"][0].__setitem__("scale", -abs(d["mat0_cert"][0]["scale"])),
        call_e4d("verify_pure_grav", "R3"),
        expected_substr="R3.mat0[0].scale: expected > 0"
    ))
    results.append(run_temp_mutation(
        "11_R3_zero_denom_A_exact", "cert_pure_grav_r3.json",
        lambda d: d["A_exact"].__setitem__(1, 0),
        call_e4d("verify_pure_grav", "R3"),
        expected_substr="R3.A_exact.den: expected > 0"
    ))
    results.append(run_temp_mutation(
        "12_R3_ragged_reg3_matrix", "cert_pure_grav_r3.json",
        lambda d: d["reg3"]["pp"]["boxes"][0]["A_int_comp"][0].append(0),
        call_e4d("verify_pure_grav", "R3"),
        expected_substr="A_int_comp.row[0]: expected"
    ))
    results.append(run_temp_mutation(
        "13_R3_dropped_spin_J55", "cert_pure_grav_r3.json",
        lambda d: d["reg1_pm"].pop("55"),
        call_e4d("verify_pure_grav", "R3"),
        expected_substr="R3: reg1_pm spin coverage mismatch"
    ))
    results.append(run_temp_mutation(
        "14_R4_tampered_g3_neg_coeff", "cert_pure_grav_r4.json",
        lambda d: d["g3_neg_coeff"].__setitem__(0, d["g3_neg_coeff"][0] + 1),
        call_e4d("verify_pure_grav", "R4"),
        expected_substr="R4: g3_neg_coeff mismatch"
    ))
    results.append(run_temp_mutation(
        "15_R4_negative_c_imp_cubed", "cert_pure_grav_r4.json",
        lambda d: d["c_imp_cubed"].__setitem__(0, -1),
        call_e4d("verify_pure_grav", "R4"),
        expected_substr="R4: c_imp_cubed mismatch"
    ))
    results.append(run_temp_mutation(
        "16_Scalar4D_tampered_fu", "cert_scalar_4d_flat.json",
        lambda d: d["f_u"][1].__setitem__(0, d["f_u"][1][0] + 1),
        call_e4d("verify_scalar_4d_flat"),
        expected_substr="Scalar4D: f_u != (1-u)^4 * u * sum a_k u^k"
    ))
    results.append(run_temp_mutation(
        "17_Scalar4D_reg3_tiling_gap", "cert_scalar_4d_flat.json",
        lambda d: d["reg3_boxes"].pop(),
        call_e4d("verify_scalar_4d_flat"),
        expected_substr="Scalar4D.reg3: tiling gap"
    ))
    def m_r3_lean_sync(ldir: Path):
        p_lean = ldir / "PureGravR3.lean"
        txt = p_lean.read_text(encoding="utf-8")
        p_lean.write_text(txt.replace("def gravR3AExact : Q := ⟨112647651301785600000000", "def gravR3AExact : Q := ⟨112647651301785600000001", 1), encoding="utf-8")
    results.append(run_temp_mutation(
        "18_R3_lean_sync_tamper", None, m_r3_lean_sync,
        lambda root, cdir, ldir: einstein_4d.verify_all(cert_dir=str(cdir), lean_mod_dir=str(ldir)),
        expected_substr="PureGravR3.gravR3AExact"
    ))

    # --- Track III: 4D Einstein-Maxwell, Strict JSON, Directed Rounding & HMRV Table 2 (19 attacks) ---
    def call_em_cert(jname, lname, pfx):
        def _run(root, cdir, ldir):
            em_4d.CERT_DIR = str(cdir)
            em_4d.LEAN_DIR = str(ldir)
            return em_4d.verify_em_certificate(jname, lname, pfx, "neg")
        return _run

    results.append(run_temp_mutation(
        "19_EMGlobal_tampered_phi1_moment", "cert_em_globalwgc.json",
        lambda d: d.__setitem__("phi1_u", [[2 * x[0], x[1]] for x in d["phi1_u"]]),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC: L1_1 mismatch"
    ))
    results.append(run_temp_mutation(
        "20_EMGlobal_tampered_forward_floor", "cert_em_globalwgc.json",
        lambda d: d["fwd_certs"]["G11"][0]["poly"].__setitem__(0, d["fwd_certs"]["G11"][0]["poly"][0] + 10**12),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC G11 int 0 coeff 0: integer floor exceeds exact rational"
    ))
    results.append(run_temp_mutation(
        "21_EMGlobal_dropped_reg1_spin", "cert_em_globalwgc.json",
        lambda d: d["reg1"]["ch1"].pop("10"),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC: RegI Ch1 missing spins"
    ))
    results.append(run_temp_mutation(
        "22_EMMixed_tampered_kappa", "cert_em_mixedwgc.json",
        lambda d: d["L1_4p2"].__setitem__(0, d["L1_4p2"][0] + 1),
        call_em_cert("cert_em_mixedwgc.json", "EMMixedWGC", "emMix"),
        expected_substr="EMMixedWGC: L1_4p2 mismatch"
    ))
    results.append(run_temp_mutation(
        "23_EMMixed_tampered_reg3_box", "cert_em_mixedwgc.json",
        lambda d: d["reg3"]["ch2"]["boxes"][0]["mat"][0].__setitem__(0, d["reg3"]["ch2"]["boxes"][0]["mat"][0][0] + 10**12),
        call_em_cert("cert_em_mixedwgc.json", "EMMixedWGC", "emMix"),
        expected_substr="EMMixedWGC RegIII ch2 box 0 (0,0): int floor > exact"
    ))
    results.append(run_temp_mutation(
        "24_EMF2W_tampered_C_pole_int", "cert_em_f2wcausality.json",
        lambda d: d.__setitem__("C_pole_int", d["C_pole_int"] - 10),
        call_em_cert("cert_em_f2wcausality.json", "EMF2WCausality", "emF2W"),
        expected_substr="EMF2WCausality: C_pole_exact > C_pole_int"
    ))
    def m_em_lean_sync(ldir: Path):
        p_lean = ldir / "EMMixedWGC.lean"
        txt = p_lean.read_text(encoding="utf-8")
        p_lean.write_text(txt.replace("⟨6083, 475⟩", "⟨6082, 475⟩", 1), encoding="utf-8")
    results.append(run_temp_mutation(
        "25_EMMixed_lean_sync_tamper", None, m_em_lean_sync,
        call_em_cert("cert_em_mixedwgc.json", "EMMixedWGC", "emMix"),
        expected_substr="LeanSync: `EMMixedWGC.emMixAExact` RHS mismatch"
    ))
    def m_em_iface_numeral(ldir: Path):
        p_lean = ldir / "EMMixedWGC.lean"
        txt = p_lean.read_text(encoding="utf-8")
        s_idx = txt.index("structure EMMixedWGCCompositionalInterface")
        t_idx = txt.index("theorem em_mixed_wgc_exact_bound", s_idx)
        iface_part = txt[s_idx:t_idx].replace("ofNatR (R := R) 19991677305600000", "ofNatR (R := R) 19991677305600001", 1)
        p_lean.write_text(txt[:s_idx] + iface_part + txt[t_idx:], encoding="utf-8")
    results.append(run_temp_mutation(
        "26_EMMixed_interface_numeral_tamper", None, m_em_iface_numeral,
        call_em_cert("cert_em_mixedwgc.json", "EMMixedWGC", "emMix"),
        expected_substr="LeanSync: `EMMixedWGC.EMMixedWGCCompositionalInterface` (structure) missing expected literal `ofNatR (R := R) 19991677305600000`"
    ))
    results.append(run_temp_mutation(
        "27_EMGlobal_neg_reg1_scale", "cert_em_globalwgc.json",
        lambda d: d["reg1"]["ch1"]["0"][0].__setitem__("scale", -1),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC RegI Ch1 l=0[0].scale: expected > 0, got -1"
    ))
    results.append(run_temp_mutation(
        "28_EMGlobal_neg_reg3_scale", "cert_em_globalwgc.json",
        lambda d: d["reg3"]["ch1"]["boxes"][0].__setitem__("scale", -1),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC.ch1.box0.scale: expected > 0, got -1"
    ))
    results.append(run_temp_mutation(
        "29_EMGlobal_tampered_reg2_r2a", "cert_em_globalwgc.json",
        lambda d: d["reg2"].__setitem__("r2a_ch1", [0, 1]),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC: RegIIa r2a mismatch vs derived!"
    ))
    results.append(run_temp_mutation(
        "30_EMGlobal_tampered_c_imp_cubed", "cert_em_globalwgc.json",
        lambda d: d["cutoff"].__setitem__("c_imp_cubed", [99, 100]),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC: c_imp_cubed mismatch vs derived!"
    ))
    results.append(run_temp_mutation(
        "31_EMGlobal_float_rat_malformed", "cert_em_globalwgc.json",
        lambda d: d.__setitem__("A_exact", [33.5, 1]),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC.A_exact.num: expected exact int, got float"
    ))
    def m_em_prefix_bypass(ldir: Path):
        p_lean = ldir / "EMMixedWGC.lean"
        txt = p_lean.read_text(encoding="utf-8")
        s_idx = txt.index("structure EMMixedWGCCompositionalInterface")
        t_idx = txt.index("theorem em_mixed_wgc_exact_bound", s_idx)
        iface_part = txt[s_idx:t_idx].replace("ofNatR (R := R) 19991677305600000", "ofNatR (R := R) 199916773056000000", 1)
        p_lean.write_text(txt[:s_idx] + iface_part + txt[t_idx:], encoding="utf-8")
    results.append(run_temp_mutation(
        "32_EMMixed_numeral_prefix_bypass", None, m_em_prefix_bypass,
        call_em_cert("cert_em_mixedwgc.json", "EMMixedWGC", "emMix"),
        expected_substr="LeanSync: `EMMixedWGC.EMMixedWGCCompositionalInterface` (structure) missing expected literal `ofNatR (R := R) 19991677305600000`"
    ))
    def m_em_reg3_tiles(ldir: Path):
        p_lean = ldir / "EMGlobalWGC.lean"
        txt = p_lean.read_text(encoding="utf-8")
        p_lean.write_text(txt.replace("(⟨5547, 4⟩, ⟨1849, 1⟩, ⟨0, 1⟩, ⟨1, 23409⟩)", "(⟨5547, 4⟩, ⟨1849, 1⟩, ⟨0, 1⟩, ⟨1, 23408⟩)", 1), encoding="utf-8")
    results.append(run_temp_mutation(
        "33_EMGlobal_reg3_tiles_tamper", None, m_em_reg3_tiles,
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="LeanSync: `EMGlobalWGC.emGlob_reg3_ch2_tiles_domain` (theorem) missing expected literal"
    ))
    def run_dup_key():
        with tempfile.TemporaryDirectory(prefix="neg_dup_") as td:
            p = Path(td) / "dup.json"
            p.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            em_4d.load_json_strict(str(p))
    results.append(expect_reject(
        "34_StrictJSON_duplicate_key", run_dup_key,
        "JSON duplicate key 'a'"
    ))
    results.append(run_temp_mutation(
        "35_EMGlobal_endpoint_vanish_tamper", "cert_em_globalwgc.json",
        lambda d: d["phi1_u"][1].__setitem__(0, d["phi1_u"][1][0] + 1),
        call_em_cert("cert_em_globalwgc.json", "EMGlobalWGC", "emGlob"),
        expected_substr="EMGlobalWGC: phi1_u^(0)(1) != 0 (IBP boundary condition)"
    ))
    def run_directed_rounding_tamper():
        import verify as vmod
        from fractions import Fraction
        r3_bad = em_4d.load_json_strict(str(CERT_DIR / "cert_pure_grav_r3.json"))
        r3_bad["A_exact"] = [378050, 10000]
        r4_ok = em_4d.load_json_strict(str(CERT_DIR / "cert_pure_grav_r4.json"))
        sc_ok = em_4d.load_json_strict(str(CERT_DIR / "cert_scalar_4d_flat.json"))
        t2_meta = {
            "r3": (r3_bad, {"eps_max_lo": Fraction("0.00132"), "C_pole_int": 124}),
            "r4": (r4_ok, {"eps_max_lo": Fraction("0.00111"), "C_pole_int": 21}),
            "sc": (sc_ok, {"eps_max_lo": Fraction("0.000066"), "C_pole_int": 79}),
        }
        vmod.verify_directed_decimal_corollaries(
            Fraction(578044175, 18450432), Fraction(6773377868108149447, 28311448964198400),
            CERT_DIR, t2_meta, {}, {}, {},
        )
    results.append(expect_reject(
        "36_DirectedRounding_tamper", run_directed_rounding_tamper,
        "PureGravR3 directed decimal"
    ))
    def run_hmrv_table2_tamper():
        from fractions import Fraction
        c_g = em_4d.load_json_strict(str(CERT_DIR / "cert_em_globalwgc.json"))
        c_m = em_4d.load_json_strict(str(CERT_DIR / "cert_em_mixedwgc.json"))
        c_f = em_4d.load_json_strict(str(CERT_DIR / "cert_em_f2wcausality.json"))
        for c_obj in (c_g, c_m, c_f):
            c_obj["_derived"] = {"eps_max_lo": Fraction(21, 10**6)}
        bad_rows = [
            ("theta=pi   ", "11.0349", "33.0782", "-14.4261", "199.92585", "-507.1523", "273.2191",
             Fraction(-4958, 100), Fraction(-4957, 100), Fraction(-3793, 100), Fraction(-3792, 100)),
        ]
        em_4d.verify_uv_completions_and_hmrv_table2({"glob": c_g, "mix": c_m, "f2w": c_f}, t2_rows_override=bad_rows)
    results.append(expect_reject(
        "37_HMRV_table2_tamper", run_hmrv_table2_tamper,
        "Expected exact F1(2,1)=-20999/2100000"
    ))
    def run_em_bmax_rounding_tamper():
        import verify as vmod
        from fractions import Fraction
        r3_ok = em_4d.load_json_strict(str(CERT_DIR / "cert_pure_grav_r3.json"))
        r4_ok = em_4d.load_json_strict(str(CERT_DIR / "cert_pure_grav_r4.json"))
        sc_ok = em_4d.load_json_strict(str(CERT_DIR / "cert_scalar_4d_flat.json"))
        c_g_bad = em_4d.load_json_strict(str(CERT_DIR / "cert_em_globalwgc.json"))
        # Slightly shrink c_imp_cubed so B_bmax drops below 59.9156 while A_exact/B_M_exact stay valid
        c_g_bad["cutoff"]["c_imp_cubed"] = [73909, 100000]
        c_g_bad["_derived"] = {"eps_max_lo": Fraction("0.000021"), "mb_floor_rat": Fraction("1187.83"), "delta_A_max": Fraction(742, 10**11)}
        t2_meta = {
            "r3": (r3_ok, {"eps_max_lo": Fraction("0.00132"), "C_pole_int": 124}),
            "r4": (r4_ok, {"eps_max_lo": Fraction("0.00111"), "C_pole_int": 21}),
            "sc": (sc_ok, {"eps_max_lo": Fraction("0.000066"), "C_pole_int": 79}),
        }
        vmod.verify_directed_decimal_corollaries(
            Fraction(578044175, 18450432), Fraction(6773377868108149447, 28311448964198400),
            CERT_DIR, t2_meta, c_g_bad, {}, {},
        )
    results.append(expect_reject(
        "38_DirectedRounding_EM_bmax_tamper", run_em_bmax_rounding_tamper,
        "EMGlobalWGC ln(M b_max) directed decimal"
    ))

    passed = sum(1 for r in results if r)
    total = len(results)
    if total != 38:
        raise RuntimeError(f"Expected 38 negative tests, ran {total}")
    print(f"\nTargeted negative-mutation suite summary: {passed}/{total} attacks deterministically REJECTED by their intended validation branch.")
    if passed != total:
        raise SystemExit(1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
