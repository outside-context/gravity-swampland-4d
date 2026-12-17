import Lean
import EftGrav4D.Kernel
import EftGrav4D.AlgebraicTools
import EftGrav4D.SharpAllSpinD5
import EftGrav4D.GlobalPDBaseline
import EftGrav4D.Dim4IRBound
import EftGrav4D.AnalyticCore4D
import EftGrav4D.AnalyticCoreEM4D
import EftGrav4D.PureGravR3
import EftGrav4D.PureGravR4
import EftGrav4D.Scalar4DFlat
import EftGrav4D.EMGlobalWGC
import EftGrav4D.EMMixedWGC
import EftGrav4D.EMF2WCausality

/-!
# EftGrav4D.AxiomAudit — Unified Build-Time Transitive Axiom Gate

Audits EVERY headline theorem across all 13 library modules (all-D >= 5 gravity, auxiliary
D >= 5 global PD and D = 4 IR-regulated baselines, 4D Einstein R^3/R^4/D^4R^4, physical 4D
flat-space scalar-graviton, and 4D Einstein-Maxwell F^4 / F^2 W bounds) AND EVERY public
declaration in `EftGrav4D.*` via `Lean.collectAxioms`, asserting strictly standard Lean
foundational axioms `[propext, Classical.choice, Quot.sound]`:
0 `sorryAx`, 0 `Lean.ofReduceBool` (`native_decide`), 0 custom axioms.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    -- 1. Core Algebraic Kernel & Bernstein / Pell / Wallis / Rodrigues Soundness
    `EftGrav4D.pole_cancellation_algebraic_ring,
    `EftGrav4D.midpoint_geometric_identity,
    `EftGrav4D.midpoint_geometric_error_bound,
    `EftGrav4D.dimension_transfer_nonneg,
    `EftGrav4D.chebyshev_pell_identity,
    `EftGrav4D.chebyshev_pell_sq_bound,
    `EftGrav4D.altSum_nonneg_and_le,
    `EftGrav4D.checkScaledBernstein1D_sound,
    `EftGrav4D.checkScaledBernstein2D_sound,
    `EftGrav4D.floor_enclosure_1D_sound,
    `EftGrav4D.floor_enclosure_2D_sound,
    `EftGrav4D.instOrderedCommRingRatQ,
    `EftGrav4D.regions_cover_all_even_spins,
    `EftGrav4D.region3_tmax_bound,
    -- 2. All-D >= 5 Scalar-Graviton & Auxiliary Baselines (Global PD, D=4 Bochner/Model IR)
    `EftGrav4D.sharpAllSpin_moment_g2_norm,
    `EftGrav4D.sharpAllSpin_moment_g3_zero,
    `EftGrav4D.sharpAllSpin_moment_grav_exact,
    `EftGrav4D.sharpN2_well_formed,
    `EftGrav4D.sharpNegA_all_mass_nonneg,
    `EftGrav4D.sharpPosB_all_mass_nonneg,
    `EftGrav4D.region1_all_19_low_spins_ok,
    `EftGrav4D.reg2_partition_and_integral_ok,
    `EftGrav4D.reg2_strict_margin_ok,
    `EftGrav4D.reg3Box_0_nonneg,
    `EftGrav4D.reg3Box_1_nonneg,
    `EftGrav4D.sharp_D5_all_spin_nonneg,
    `EftGrav4D.swampland_sharp_all_spin_D_ge_5,
    `EftGrav4D.swampland_global_all_spin_K48,
    `EftGrav4D.zero_origin_of_two_sided_pd_bound,
    `EftGrav4D.dim4_ir_log_divergence_unbounded,
    `EftGrav4D.exp_9_gt_8100,
    `EftGrav4D.dim4_bound_mu100_exact,
    `EftGrav4D.dim4_MrNeg_all_u_nonneg,
    `EftGrav4D.dim4_askey_specs_admissible,
    `EftGrav4D.dim4_18_boxes_pairwise_disjoint,
    `EftGrav4D.dim4_18_boxes_tile_domain,
    `EftGrav4D.dim4_all_18_Q3_boxes_ok,
    `EftGrav4D.swampland_dim4_model_exact_mu100,
    `EftGrav4D.swampland_dim4_model_mu100,
    -- 3. 4D Analytic Cores (beta=0, beta=4, beta=8) & BKZ D^4 R^4 Window
    `EftGrav4D.wallis_upper_step_lt,
    `EftGrav4D.wallis_upper_lt_four_thirds_of_ge8,
    `EftGrav4D.wallis_even_small_and_base_ok,
    `EftGrav4D.wallis_odd_small_ok,
    `EftGrav4D.wallis_even_lt_four_thirds_all,
    `EftGrav4D.wallis_odd_lt_upper_step,
    `EftGrav4D.wallis_odd_lt_four_thirds_all,
    `EftGrav4D.beta0_rem1_universal_lt_bounds,
    `EftGrav4D.rodrigues_beta8_monotone_ratio,
    `EftGrav4D.beta8_rem1_poly_envelope,
    `EftGrav4D.beta8_bump_C8_exact_ok,
    `EftGrav4D.beta8_split_domain_tail_ok,
    `EftGrav4D.poly2_col_compress_le,
    `EftGrav4D.four_region_partition_covers_all_spins,
    `EftGrav4D.finite_impact_parameter_positivity,
    `EftGrav4D.log_19_20_taylor_sum_exact,
    `EftGrav4D.pure_grav_bkz_upper_pp_even,
    `EftGrav4D.pure_grav_bkz_upper_pm,
    `EftGrav4D.pure_grav_bkz_lower_pp,
    `EftGrav4D.pure_grav_bkz_lower_pm,
    `EftGrav4D.rodrigues_beta4_monotone_ratio,
    `EftGrav4D.rodrigues_beta4_strict_lt,
    `EftGrav4D.beta4_bump_C4_exact_ok,
    `EftGrav4D.beta4_rem1_poly_envelope_q0,
    `EftGrav4D.beta4_rem1_poly_envelope_q1,
    `EftGrav4D.beta4_rem1_poly_envelope_q2,
    `EftGrav4D.beta4_rem1_poly_envelope_q3,
    `EftGrav4D.beta4_split_domain_tail_ok,
    `EftGrav4D.em_Ig1_pole_cancellation,
    `EftGrav4D.em_I01_pole_cancellation,
    -- 4. Pure 4D Einstein Gravity R^3 & R^4 & Physical 4D Flat-Space Scalar-Graviton
    `EftGrav4D.gravR3_low_energy_moments_exact,
    `EftGrav4D.gravR3_light_matter_nonneg,
    `EftGrav4D.gravR3_reg1_pp_all_ok,
    `EftGrav4D.gravR3_reg1_pm_all_ok,
    `EftGrav4D.gravR3_reg2_exact_gates_ok,
    `EftGrav4D.gravR3_reg3_pp_tiles_domain,
    `EftGrav4D.gravR3_reg3_pm_tiles_domain,
    `EftGrav4D.gravR3_reg3_pp_all_ok,
    `EftGrav4D.gravR3_reg3_pm_all_ok,
    `EftGrav4D.gravR3_c_pole_ub_ok,
    `EftGrav4D.pure_grav_4d_R3_exact_bound,
    `EftGrav4D.gravR4_low_energy_moments_exact,
    `EftGrav4D.gravR4_light_matter_nonneg,
    `EftGrav4D.gravR4_reg1_pp_all_ok,
    `EftGrav4D.gravR4_reg1_pm_all_ok,
    `EftGrav4D.gravR4_reg2_exact_gates_ok,
    `EftGrav4D.gravR4_reg3_pp_tiles_domain,
    `EftGrav4D.gravR4_reg3_pm_tiles_domain,
    `EftGrav4D.gravR4_reg3_pp_all_ok,
    `EftGrav4D.gravR4_reg3_pm_all_ok,
    `EftGrav4D.gravR4_c_pole_ub_ok,
    `EftGrav4D.pure_grav_4d_R4_mixed_bound,
    `EftGrav4D.pure_grav_4d_R4_exact_bound,
    `EftGrav4D.sc4D_moments_and_norm_exact,
    `EftGrav4D.sc4D_G1_nonneg_ok,
    `EftGrav4D.sc4D_fwd_nonneg_ok,
    `EftGrav4D.sc4D_reg1_all_ok,
    `EftGrav4D.sc4D_reg2_exact_gates_ok,
    `EftGrav4D.sc4D_reg3_tiles_domain,
    `EftGrav4D.sc4D_reg3_all_ok,
    `EftGrav4D.sc4D_c_pole_ub_ok,
    `EftGrav4D.swampland_scalar_4d_flat_exact,
    -- 5. 4D Einstein-Maxwell (EMGlobalWGC, EMMixedWGC, EMF2WCausality)
    `EftGrav4D.emGlob_moments_exact,
    `EftGrav4D.emGlob_forward_floors_all_ok,
    `EftGrav4D.emGlob_reg1_ch1_all_ok,
    `EftGrav4D.emGlob_reg1_ch2_all_ok,
    `EftGrav4D.emGlob_reg2_exact_gates_ok,
    `EftGrav4D.emGlob_reg3_ch1_tiles_domain,
    `EftGrav4D.emGlob_reg3_ch1_all_ok,
    `EftGrav4D.emGlob_reg3_ch2_tiles_domain,
    `EftGrav4D.emGlob_reg3_ch2_all_ok,
    `EftGrav4D.emGlob_c_pole_ub_ok,
    `EftGrav4D.em_global_wgc_exact_bound,
    `EftGrav4D.emMix_moments_exact,
    `EftGrav4D.emMix_forward_floors_all_ok,
    `EftGrav4D.emMix_reg1_ch1_all_ok,
    `EftGrav4D.emMix_reg1_ch2_all_ok,
    `EftGrav4D.emMix_reg2_exact_gates_ok,
    `EftGrav4D.emMix_reg3_ch1_tiles_domain,
    `EftGrav4D.emMix_reg3_ch1_all_ok,
    `EftGrav4D.emMix_reg3_ch2_tiles_domain,
    `EftGrav4D.emMix_reg3_ch2_all_ok,
    `EftGrav4D.emMix_c_pole_ub_ok,
    `EftGrav4D.em_mixed_wgc_exact_bound,
    `EftGrav4D.emF2W_moments_exact,
    `EftGrav4D.emF2W_forward_floors_all_ok,
    `EftGrav4D.emF2W_reg1_ch1_all_ok,
    `EftGrav4D.emF2W_reg1_ch2_all_ok,
    `EftGrav4D.emF2W_reg2_exact_gates_ok,
    `EftGrav4D.emF2W_reg3_ch1_tiles_domain,
    `EftGrav4D.emF2W_reg3_ch1_all_ok,
    `EftGrav4D.emF2W_reg3_ch2_tiles_domain,
    `EftGrav4D.emF2W_reg3_ch2_all_ok,
    `EftGrav4D.emF2W_c_pole_ub_ok,
    `EftGrav4D.em_f2w_causality_exact_bound
  ]
  for n in targets do
    if !env.contains n then
      throwError s!"MISSING DECLARATION in AxiomAudit targets: {n}!"
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `EftGrav4D && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in EftGrav4D declaration {n}!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} audited theorems + ALL {count} EftGrav4D.* declarations verified: 0 sorry, 0 native_decide, strictly standard axioms."
