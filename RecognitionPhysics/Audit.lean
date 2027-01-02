/-
  RecognitionPhysics/Audit.lean

  The claim sheet for this library.

  Part 1 asks Lean, for every constant declared in every module of the library,
  which axioms it depends on, and stops the build if any constant depends on
  anything outside Lean's three standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). No custom axioms, no `sorryAx`, and no compiler-trusting
  `Lean.ofReduceBool` proofs are permitted anywhere in the library.

  Part 2 prints the axiom basis of every headline theorem and certificate by
  name. `scripts/audit_axioms.py` elaborates this file and compares what Lean
  prints against `audit/manifest.json`.
-/

import RecognitionPhysics

namespace RecognitionPhysics.Audit

open Lean Elab Command

/-- Is `m` one of the library's mathematical modules? The root file only
re-exports, and this audit module is tooling. -/
def inLibrary (m : Name) : Bool :=
  (`RecognitionPhysics).isPrefixOf m && m != `RecognitionPhysics && m != `RecognitionPhysics.Audit

/-- Collect the axioms of every constant declared in the library using a single
shared traversal of Lean's built-in `Lean.CollectAxioms.collect`, print a
summary, and fail if the root re-export module declares any constants or if any
library constant depends on anything outside `propext`, `Classical.choice`, and
`Quot.sound`. -/
elab "#audit_every_declaration" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let modNames := env.header.moduleNames
  let mut consts : Array (Name × ConstantInfo) := #[]
  let mut rootConsts : Array Name := #[]
  for (n, ci) in env.constants do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := modNames[idx.toNat]!
      if inLibrary m then
        consts := consts.push (n, ci)
      else if m == `RecognitionPhysics then
        rootConsts := rootConsts.push n
    | none => pure ()
  unless rootConsts.isEmpty do
    let lines := rootConsts.toList.map fun n => s!"  {n}"
    throwError "root re-export module RecognitionPhysics must not declare constants:\n{"\n".intercalate lines}"
  let modules := (modNames.filter inLibrary).size
  let mut theorems := 0
  for (_, ci) in consts do
    if ci matches .thmInfo _ then theorems := theorems + 1
  let action : CollectAxioms.M Unit :=
    consts.forM fun (n, _) => CollectAxioms.collect n
  let (_, st) := (action.run env).run {}
  let badAxioms := st.axioms.filter fun a => !allowed.contains a
  logInfo m!"every-declaration audit: modules={modules} constants={consts.size} theorems={theorems} union_axioms={st.axioms.size} outside_allowed={badAxioms.size}"
  unless badAxioms.isEmpty do
    let mut offenders : Array (Name × Array Name) := #[]
    for (n, _) in consts do
      let axs ← collectAxioms n
      let bad := axs.filter fun a => !allowed.contains a
      unless bad.isEmpty do
        offenders := offenders.push (n, bad)
    let lines := offenders.toList.map fun (n, axs) => s!"  {n}: {axs}"
    throwError "constants depending on an axiom outside propext, Classical.choice, and Quot.sound:\n{"\n".intercalate lines}"

end RecognitionPhysics.Audit

/-! ## Part 1: every declaration in the library -/

#audit_every_declaration

/-! ## Part 2: headline declarations by name -/

/-! ### Core forcing chain and 8-point Fourier algebra -/

/-! #### Cost: the unique mismatch cost `J` -/

section Cost
open RecognitionPhysics.Cost.FunctionalEquation

#print axioms composition_logCurvature_forces_jcost
#print axioms jcost_characterization
#print axioms Jcost_satisfies_composition_law
#print axioms jcost_hasLogCurvature_one
#print axioms hasLogCurvature_full_filter_forces_zero
#print axioms logCurvature_forces_normalized
#print axioms dAlembert_continuous_of_log_curvature
#print axioms dAlembert_classification
#print axioms dAlembert_contDiff_top
#print axioms dAlembert_cosh_of_deriv2

end Cost

/-! ## Forcing: the golden ratio -/

section GoldenRatio
open RecognitionPhysics.Forcing.GoldenRatio

#print axioms phi_equation
#print axioms closure_forces_golden_equation
#print axioms level_closure_iff
#print axioms self_similar_forces_golden_constraint
#print axioms golden_constraint_unique
#print axioms phi_unique_self_similar
#print axioms self_similar_ratio_eq_phi
#print axioms goldenSelfSimilar
#print axioms existsUnique_golden_ratio
#print axioms golden_ratio_forced

end GoldenRatio

/-! ## Forcing: the eight-step Gray cycle -/

section EightTick
open RecognitionPhysics.Forcing.EightTick

#print axioms min_ticks_cover
#print axioms eight_tick_min
#print axioms grayCover_min_ticks
#print axioms grayCover_eight_tick_min
#print axioms grayCycle3_bijective
#print axioms grayCycle3_oneBit_step
#print axioms grayCycle3
#print axioms grayCover3
#print axioms eight_is_minimal_gray_period

end EightTick

/-! ## Forcing: three dimensions from linking -/

section ThreeDimensions
open RecognitionPhysics.Forcing.ThreeDimensions

#print axioms linking_iff_three
#print axioms existsUnique_linking_dimension
#print axioms detects_three
#print axioms linking_forces_three
#print axioms not_detects_of_ne_three
#print axioms not_detects_zero
#print axioms not_detects_one
#print axioms unknot_isEmbedding
#print axioms retract_comp_core
#print axioms unknotComplementH1_ne_zero
#print axioms detects_three_of_circleH1
#print axioms CircleHomology.circle_H1_iso_int
#print axioms ArcComplement.arcComplementsAcyclic
#print axioms HighDim.forces_D3_of_arcAcyclic

end ThreeDimensions

/-! ## Spectral: the 8-point Fourier transform -/

section DFT8
open RecognitionPhysics.Spectral

#print axioms omega8_pow_8
#print axioms omega8_pow_ne_one
#print axioms roots_of_unity_sum
#print axioms dft8_column_orthonormal
#print axioms dft8_row_orthonormal
#print axioms dft8_unitary
#print axioms dft8_shift_eigenvector
#print axioms dft8_diagonalizes_shift
#print axioms dft8_mode_neutral
#print axioms inverse_dft_expansion
#print axioms dft8_neutral_subspace
#print axioms shift_eigenvector_unique
#print axioms neutralSubspace_eq_span
#print axioms finrank_neutralSubspace
#print axioms finrank_span_neutral_modes

end DFT8


/-! ### Fundamental physics and physical ethics -/

-- Core
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_unit0
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_eq_sq
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_symm
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_nonneg
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_pos_of_ne_one
#print axioms RecognitionPhysics.Ethics.Cost.Jcost_eq_zero_iff
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.cost_nonneg
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.cost_eq_zero_iff_balanced
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.cost_pos_of_not_balanced
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.skewAbs_eq_zero_iff_balanced
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.pairSkew_antisymm
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.pairSkew_eq_zero_of_balanced
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.sqrt_mul_pos
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.Jcost_geom_mean_le
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.Jcost_geom_mean_lt
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.geom_mean_conserves_logflow
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_bonds
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_mult
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_mult_other
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_conserves_logflow
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibrate_pair_equalizes_log_flows
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_cost
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.cost_pair_decomposition
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_cost_le
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_strictly_lowers_cost
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.geom_mean_unique_min_of_product
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_incidentBonds
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_no_third_party_harm
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.equilibratePair_lowers_participant_cost
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.reciprocalPair_pairSkew
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.reciprocalPair_skew_ne_zero
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.lovedPair_pairSkew_zero
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.lovedPair_cost_lt
#print axioms RecognitionPhysics.Ethics.BondConservation.BondLedger.love_changes_pair_skew
#print axioms RecognitionPhysics.Ethics.netLogFlow_eq_zero_of_balanced
#print axioms RecognitionPhysics.Ethics.MoralState.admissible_of_balanced
#print axioms RecognitionPhysics.Ethics.Harm.applyAction_bonds
#print axioms RecognitionPhysics.Ethics.Harm.applyAction_mult
#print axioms RecognitionPhysics.Ethics.Harm.applyAction_incidentBonds
#print axioms RecognitionPhysics.Ethics.Harm.harm_nonneg
#print axioms RecognitionPhysics.Ethics.Harm.harm_self_zero_of_internalized
#print axioms RecognitionPhysics.Ethics.Harm.neutral_action_harm_zero
#print axioms RecognitionPhysics.Ethics.Harm.conserved_logFlow
#print axioms RecognitionPhysics.Ethics.Harm.exists_negative_harm_off_balance
#print axioms RecognitionPhysics.Ethics.Consent.ledgerConsent_iff_harm_nonpos
#print axioms RecognitionPhysics.Ethics.Consent.ledgerConsent_of_internalized
#print axioms RecognitionPhysics.Ethics.Consent.ledgerConsent_neutral
#print axioms RecognitionPhysics.Ethics.Consent.ledgerConsent_iff_harm_zero_of_balanced
#print axioms RecognitionPhysics.Ethics.Consent.ledgerConsent_depends_on_agent
#print axioms RecognitionPhysics.Ethics.Consent.nonworsening_without_authorship
#print axioms RecognitionPhysics.Ethics.Consent.authorship_without_nonworsening
-- BornRule
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_nonneg
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_le_one
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_singleton
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_total
#print axioms RecognitionPhysics.Physics.BornRule.norm_phaseRotate
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_phase_invariant
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_disjoint_union
#print axioms RecognitionPhysics.Physics.BornRule.twoBranchSignal_normalized
#print axioms RecognitionPhysics.Physics.BornRule.sector_matches_cos_branch
#print axioms RecognitionPhysics.Physics.BornRule.sector_matches_sin_branch
#print axioms RecognitionPhysics.Physics.BornRule.born_weight_forced
#print axioms RecognitionPhysics.Physics.BornRule.modeLocal_born_unique
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_nonneg
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_total
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_phase_invariant
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_additive
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_calibrated
#print axioms RecognitionPhysics.Physics.BornRule.hybridWitness_normalized
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_hybridWitness_zero
#print axioms RecognitionPhysics.Physics.BornRule.sectorMeasure_hybridWitness_zero
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_ne_born
#print axioms RecognitionPhysics.Physics.BornRule.contextualMeasure_not_modeLocal
#print axioms RecognitionPhysics.Physics.BornRule.mode_locality_load_bearing
-- BornRuleForcing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.ledgerRead_of_additive
#print axioms RecognitionPhysics.Physics.BornRuleForcing.unitInterval_additive_nonneg_identity
#print axioms RecognitionPhysics.Physics.BornRuleForcing.register_response_forced_square
#print axioms RecognitionPhysics.Physics.BornRuleForcing.born_rule_from_ledger_primitives
#print axioms RecognitionPhysics.Physics.BornRuleForcing.two_register_born_from_ledger_primitives
#print axioms RecognitionPhysics.Physics.BornRuleForcing.register_locality_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.ledger_read_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.normalization_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.null_register_silence_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.nonnegativity_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.two_register_support_load_bearing
#print axioms RecognitionPhysics.Physics.BornRuleForcing.amplitude_mod_sq_eq_weight
#print axioms RecognitionPhysics.Physics.BornRuleForcing.kernel_match_pointwise
#print axioms RecognitionPhysics.Physics.BornRuleForcing.integral_cot_from_theta
#print axioms RecognitionPhysics.Physics.BornRuleForcing.measurement_bridge_C_eq_2A
#print axioms RecognitionPhysics.Physics.BornRuleForcing.weight_equals_born_sin
#print axioms RecognitionPhysics.Physics.BornRuleForcing.weight_equals_born_cos
#print axioms RecognitionPhysics.Physics.BornRuleForcing.gibbsCosProb_eq
#print axioms RecognitionPhysics.Physics.BornRuleForcing.gibbsSinProb_eq
#print axioms RecognitionPhysics.Physics.BornRuleForcing.gibbs_normalization_forces_exponent_two
#print axioms RecognitionPhysics.Physics.BornRuleForcing.modeLocal_born_unique_from_jcost_gibbs
#print axioms RecognitionPhysics.Physics.BornRuleForcing.dft8_preserves_norm_sq
#print axioms RecognitionPhysics.Physics.BornRuleForcing.dft8_preserves_normalized
#print axioms RecognitionPhysics.Physics.BornRuleForcing.dft8_preserves_sector_total
-- ChargeCurrent
#print axioms RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent.chargeDensity_eq_divE
#print axioms RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent.current_conservation
#print axioms RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent.current_conservation_sum
#print axioms RecognitionPhysics.Physics.Electromagnetism.ChargeCurrent.em_current_is_conserved
-- HomogeneousMaxwell
#print axioms RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell.gauss_magnetic
#print axioms RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell.faraday_z
#print axioms RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell.faraday_x
#print axioms RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell.faraday_y
#print axioms RecognitionPhysics.Physics.Electromagnetism.HomogeneousMaxwell.homogeneousMaxwellCert
-- InhomogeneousMaxwell
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.gauss_electric
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.ampere_x
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.ampere_y
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.ampere_z
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.trivial_isSourceFree
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.source_conserved
#print axioms RecognitionPhysics.Physics.Electromagnetism.InhomogeneousMaxwell.inhomogeneousMaxwellCert
-- MaxwellDEC
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.energy2_nonneg_pointwise
-- SpacetimeLattice
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.dir4_count
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.shift_comm
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.fieldStrength_eq_curl
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.fieldStrength_antisymm
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.fieldStrength_self
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.trivial_fieldStrength_zero
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.fieldStrength_gauge_invariant
#print axioms RecognitionPhysics.Physics.Electromagnetism.SpacetimeLattice.dF_zero
-- FineStructure
#print axioms RecognitionPhysics.Physics.FineStructure.alphaInv_from_record_v192
#print axioms RecognitionPhysics.Physics.FineStructure.alphaInvSigmaV192_values
#print axioms RecognitionPhysics.Physics.FineStructure.measured_above_both_v192
-- MassTable
#print axioms RecognitionPhysics.Physics.MassTable.MassRatiosProved.mass_ratio_from_rung_difference
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.M0_pos
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.general_anchor_ratio
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.same_Z_ratio
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.delta_gap_lep_down_sum
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.up_charm_over_up
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.up_top_over_charm
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.up_top_over_up
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.down_strange_over_down
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.down_bottom_over_strange
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.down_bottom_over_down
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.lep_muon_over_electron
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.lep_tau_over_muon
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.lep_tau_over_electron
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.gen1_up_over_down
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.gen2_charm_over_strange
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.gen3_top_over_bottom
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.cross_sector_ratio_not_universal
#print axioms RecognitionPhysics.Physics.MassTable.AnchorMassRatioTable.anchorMassRatioTableCert_holds
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.PDG_ratio_mu_e_bounds
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.PDG_ratio_tau_mu_bounds
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.PDG_ratio_tau_e_bounds
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.PDG_mu_e_exceeds_phi11
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.mu_e_ratio_residual_lt_4pct
#print axioms RecognitionPhysics.Physics.MassTable.LeptonPDGRatioAudit.PDG_tau_mu_below_phi6
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.sin2_theta_W_bounds
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.cos2_theta_W_bounds
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.wz_ratio_eq_cos2
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.wz_ratio_bounds
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.wz_ratio_exp_comparison
#print axioms RecognitionPhysics.Physics.MassTable.BosonVerification.wz_ratio_shortfall
#print axioms RecognitionPhysics.Physics.MassTable.ElectroweakMasses.z_mass_bounds
#print axioms RecognitionPhysics.Physics.MassTable.ElectroweakMasses.z_relative_error
#print axioms RecognitionPhysics.Physics.MassTable.ElectroweakMasses.wz_ratio_eq_cos
-- Motion
#print axioms RecognitionPhysics.Physics.Motion.bonds24_length
#print axioms RecognitionPhysics.Physics.Motion.bonds24_nodup
#print axioms RecognitionPhysics.Physics.Motion.bonds24_norm
#print axioms RecognitionPhysics.Physics.Motion.mul_closed
#print axioms RecognitionPhysics.Physics.Motion.conj_closed
#print axioms RecognitionPhysics.Physics.Motion.one2_debit
#print axioms RecognitionPhysics.Physics.Motion.toQ_hm
#print axioms RecognitionPhysics.Physics.Motion.toQ_cj
#print axioms RecognitionPhysics.Physics.Motion.toQ_dbl
#print axioms RecognitionPhysics.Physics.Motion.toQ_one2
#print axioms RecognitionPhysics.Physics.Motion.toQ_injective
#print axioms RecognitionPhysics.Physics.Motion.normSq_toQ
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_length
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_nodup
#print axioms RecognitionPhysics.Physics.Motion.mem_bondsQ
#print axioms RecognitionPhysics.Physics.Motion.one_mem_bondsQ
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_mul_mem
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_star_mem
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_normSq
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_star_mul
#print axioms RecognitionPhysics.Physics.Motion.bondsQ_mul_star
#print axioms RecognitionPhysics.Physics.Motion.perm_of_maps
#print axioms RecognitionPhysics.Physics.Motion.star_perm
#print axioms RecognitionPhysics.Physics.Motion.sum_reindex
#print axioms RecognitionPhysics.Physics.Motion.twosided_perm
#print axioms RecognitionPhysics.Physics.Motion.cancel_two
#print axioms RecognitionPhysics.Physics.Motion.sym_D
#print axioms RecognitionPhysics.Physics.Motion.sym_DM
#print axioms RecognitionPhysics.Physics.Motion.sym_W
#print axioms RecognitionPhysics.Physics.Motion.refl_D
#print axioms RecognitionPhysics.Physics.Motion.refl_DM
#print axioms RecognitionPhysics.Physics.Motion.refl_W
#print axioms RecognitionPhysics.Physics.Motion.factor_left
#print axioms RecognitionPhysics.Physics.Motion.law4_sym
#print axioms RecognitionPhysics.Physics.Motion.law4_refl
#print axioms RecognitionPhysics.Physics.Motion.law4_sym_bonds
#print axioms RecognitionPhysics.Physics.Motion.iQ_mem
#print axioms RecognitionPhysics.Physics.Motion.jQ_mem
#print axioms RecognitionPhysics.Physics.Motion.commutes_ij_real
#print axioms RecognitionPhysics.Physics.Motion.one_conj
#print axioms RecognitionPhysics.Physics.Motion.hop_unique
-- Standalone
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_even_inv_pow_four
#print axioms RecognitionPhysics.Physics.Standalone.summable_odd_inv_pow_four
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_odd_inv_pow_four
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_eta_four
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_shift_zeta_four
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_shift_eta_four
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_boseKernel_expansion
#print axioms RecognitionPhysics.Physics.Standalone.hasSum_fermiKernel_expansion
#print axioms RecognitionPhysics.Physics.Standalone.complex_Gamma_four
#print axioms RecognitionPhysics.Physics.Standalone.mellin_boseKernel_eq
#print axioms RecognitionPhysics.Physics.Standalone.mellin_fermiKernel_eq
#print axioms RecognitionPhysics.Physics.Standalone.fermi_bose_ratio
#print axioms RecognitionPhysics.Physics.Standalone.bosonic_dof_eq
#print axioms RecognitionPhysics.Physics.Standalone.quark_dof_eq
#print axioms RecognitionPhysics.Physics.Standalone.charged_lepton_dof_eq
#print axioms RecognitionPhysics.Physics.Standalone.neutrino_dof_eq
#print axioms RecognitionPhysics.Physics.Standalone.fermionic_dof_eq
#print axioms RecognitionPhysics.Physics.Standalone.fermion_boltzmann_forced
#print axioms RecognitionPhysics.Physics.Standalone.g_star_derived_eq
#print axioms RecognitionPhysics.Physics.Standalone.g_star_derived_eq_decimal
#print axioms RecognitionPhysics.Physics.Standalone.phi_pos
#print axioms RecognitionPhysics.Physics.Standalone.one_lt_phi
#print axioms RecognitionPhysics.Physics.Standalone.phi_ne_zero
#print axioms RecognitionPhysics.Physics.Standalone.phi_sq_eq
#print axioms RecognitionPhysics.Physics.Standalone.phi_lt_onePointSixTwo
#print axioms RecognitionPhysics.Physics.Standalone.phi_gt_onePointSixOne
#print axioms RecognitionPhysics.Physics.Standalone.jcost_phi_closed
#print axioms RecognitionPhysics.Physics.Standalone.phi_pow_four_eq
#print axioms RecognitionPhysics.Physics.Standalone.predictedPresentAmplitude_closed
#print axioms RecognitionPhysics.Physics.Standalone.predictedPresentAmplitude_band
#print axioms RecognitionPhysics.Physics.Standalone.rho_pos
#print axioms RecognitionPhysics.Physics.Standalone.rho_nonneg
#print axioms RecognitionPhysics.Physics.Standalone.rho_lt_one
#print axioms RecognitionPhysics.Physics.Standalone.one_sub_rho
#print axioms RecognitionPhysics.Physics.Standalone.probMass_pos
#print axioms RecognitionPhysics.Physics.Standalone.probMass_tsum_one
#print axioms RecognitionPhysics.Physics.Standalone.meanRung_eq_phi
#print axioms RecognitionPhysics.Physics.Standalone.probMass_eq_inv_pow
#print axioms RecognitionPhysics.Physics.Standalone.neglog_probMass
#print axioms RecognitionPhysics.Physics.Standalone.forcedEntropy_eq
#print axioms RecognitionPhysics.Physics.Standalone.probMass_summable
#print axioms RecognitionPhysics.Physics.Standalone.probMass_le_one
#print axioms RecognitionPhysics.Physics.Standalone.forcedEntropy_summable
#print axioms RecognitionPhysics.Physics.Standalone.shannon_product_mass_summable
#print axioms RecognitionPhysics.Physics.Standalone.shannon_product_mass_tsum
#print axioms RecognitionPhysics.Physics.Standalone.shannon_product_entropy_summable
#print axioms RecognitionPhysics.Physics.Standalone.shannon_product_entropy_add
#print axioms RecognitionPhysics.Physics.Standalone.finProbMass_pos
#print axioms RecognitionPhysics.Physics.Standalone.peel_mass
#print axioms RecognitionPhysics.Physics.Standalone.finProbMass_le_one_of_norm
#print axioms RecognitionPhysics.Physics.Standalone.fin_succ_package
#print axioms RecognitionPhysics.Physics.Standalone.finProbMass_zero
#print axioms RecognitionPhysics.Physics.Standalone.fin_zero_general_package
#print axioms RecognitionPhysics.Physics.Standalone.fin_general_package_succ
#print axioms RecognitionPhysics.Physics.Standalone.fin_general_package_all
#print axioms RecognitionPhysics.Physics.Standalone.finDepthEntropy_eq_mul

-- Gravity (smooth-variation Einstein-Hilbert vacuum equations)
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_det
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_det_of_ne_zero
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_matrix_inv
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_sqrt_abs_det
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_sqrt_abs_inv_det
#print axioms RecognitionPhysics.Physics.Gravity.partialDeriv_comm_infty
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_partialDeriv_param_infty
#print axioms RecognitionPhysics.Physics.Gravity.integral_partialDeriv_eq_zero_infty
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_integral_of_smooth_compact_infty
#print axioms RecognitionPhysics.Physics.Gravity.exists_smooth_compact_bump
#print axioms RecognitionPhysics.Physics.Gravity.eq_zero_of_integral_mul_eq_zero
#print axioms RecognitionPhysics.Physics.Gravity.metric_compat_cov
#print axioms RecognitionPhysics.Physics.Gravity.metric_compat_contra
#print axioms RecognitionPhysics.Physics.Gravity.christoffel_contract_eq_deriv_vol
#print axioms RecognitionPhysics.Physics.Gravity.ricci_symm
#print axioms RecognitionPhysics.Physics.Gravity.einstein_symm
#print axioms RecognitionPhysics.Physics.Gravity.einstein_zero_iff_ricci_zero
#print axioms RecognitionPhysics.Physics.Gravity.voss_weyl_divergence
#print axioms RecognitionPhysics.Physics.Gravity.minkowski_einstein_zero
#print axioms RecognitionPhysics.Physics.Gravity.curvedLorentzian_einstein_ne_zero
#print axioms RecognitionPhysics.Physics.Gravity.exists_pos_variedInv_nondeg
#print axioms RecognitionPhysics.Physics.Gravity.palatini_identity
#print axioms RecognitionPhysics.Physics.Gravity.contracted_palatini_eq_div
#print axioms RecognitionPhysics.Physics.Gravity.hasDerivAt_ehDensity
#print axioms RecognitionPhysics.Physics.Gravity.einstein_hilbert_first_variation
#print axioms RecognitionPhysics.Physics.Gravity.stationary_iff_einstein_zero
#print axioms RecognitionPhysics.Physics.Gravity.stationary_iff_ricci_zero
#print axioms RecognitionPhysics.Physics.Gravity.minkowski_stationary
#print axioms RecognitionPhysics.Physics.Gravity.curvedLorentzian_not_stationary

/-! ## Cost and scale -/

#print axioms RecognitionPhysics.Foundation.GoldenScaling.framework_scales_phi
#print axioms RecognitionPhysics.Foundation.GoldenScaling.similarity_of_additive_reading
#print axioms RecognitionPhysics.Foundation.GoldenScaling.initialCostlyJoin_additive
#print axioms RecognitionPhysics.Foundation.NativeReporting.recognition_science_unit_reporting
#print axioms RecognitionPhysics.Foundation.NativeReporting.reported_normalized_cost_eq_jcost
#print axioms RecognitionPhysics.Foundation.NativeReporting.native_reporting_allows_irrational_alteration
#print axioms RecognitionPhysics.Cost.TraceRationalExponent.exponent_is_positive_integer

/-! ## Exchange histories and spectra -/

#print axioms RecognitionPhysics.Exchange.Histories.swapEquiv_iff_localHistory_eq
#print axioms RecognitionPhysics.Exchange.Walks.equivalent_iff_closedWalks
#print axioms RecognitionPhysics.Exchange.Walks.equivalent_iff_closedWalkTraces
#print axioms RecognitionPhysics.Exchange.Walks.routes_eq_iff
#print axioms RecognitionPhysics.Exchange.Traces.unitary_iff_traces
#print axioms RecognitionPhysics.Exchange.SpectralMoment.centered_trace_pos

/-! ## Physical bonds and effects -/

#print axioms RecognitionPhysics.Ethics.Effects.active_ledger_recovered
#print axioms RecognitionPhysics.Ethics.Effects.effect_realizes
#print axioms RecognitionPhysics.Ethics.Effects.net_harm_telescopes
#print axioms RecognitionPhysics.Ethics.Effects.incidence_iff_two_probe_response

/-! ## Decisions and finite quantum recovery -/

#print axioms RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery.supremum_sharp_decision_recovery
#print axioms RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery.two_qubit_consequence_suprema_fullRecovery
#print axioms RecognitionPhysics.Consciousness.FiniteRecoveryChannel.fullRecoveryTarget_CPTP
#print axioms RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples.two_calibrated_qubit_decisions_fullRecovery
#print axioms RecognitionPhysics.Consciousness.CalibratedDecisionRecovery.not_preserves_zero_contrast

/-! ## Boundary data and quantum structure -/

#print axioms RecognitionPhysics.Holography.CellGluedPair.seam_readable
#print axioms RecognitionPhysics.Holography.CellGluedPair.seam_determined
#print axioms RecognitionPhysics.QFT.ExchangePositivity.involution_eq_id_of_nonneg
#print axioms RecognitionPhysics.Quantum.RecognitionFirst.NativeMassShellClock.lattice_clock_strict_slowing
#print axioms RecognitionPhysics.Quantum.PureTwoQubit.EntropyConcurrence.pure_two_qubit_entropy_positive_unconditional
#print axioms RecognitionPhysics.ConstantsOfNature.NeutrinoReadout.endpoint_and_gaps_injective
#print axioms RecognitionPhysics.Masses.JointPositiveTransferGroup.spectral_pairing_conserved

/- Constants and normalized units -/
#print axioms RecognitionPhysics.Derivation.Cost.Jmetric_triangle_FALSE
#print axioms RecognitionPhysics.Derivation.Cost.Jcost_small_strain_coefficient_iff
#print axioms RecognitionPhysics.Derivation.Constants.phi_irrational
#print axioms RecognitionPhysics.Derivation.Constants.hbar_eq_phi_inv_fifth
#print axioms RecognitionPhysics.Derivation.Constants.kappa_einstein_mul_hbar
#print axioms RecognitionPhysics.Derivation.Constants.w8_pos
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability.exists_unique_positiveBalance
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel.stationary
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaVacuumHistoryProbe.same_immediate_return_different_four_history
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.full_selection_iff_pairwise
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.distinct_readouts_refute_selection

/- Cycles, dimensions and Fourier modes -/
#print axioms RecognitionPhysics.Derivation.Patterns.GrayCycleBRGC.brgcPath_injective
#print axioms RecognitionPhysics.Derivation.Patterns.GrayCycleBRGC.brgc_oneBit_step
#print axioms RecognitionPhysics.Derivation.Foundation.T7CycleRealization.grayCycle3ClosedWalk_hamiltonian
#print axioms RecognitionPhysics.Derivation.Foundation.DimensionForcing.linking_requires_D3
#print axioms RecognitionPhysics.Derivation.Foundation.DimensionForcing.eight_tick_forces_D3
#print axioms RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing.spectral_completeness_boundary

/- Finite quantum cones and history spaces -/
#print axioms RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ppt_boundary
#print axioms RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.positive_map_boundary
#print axioms RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.exists_positive_indecomposable_of_product_gt_six
#print axioms RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit.carrier_separable

/- Strong continuity, dynamics and physical scales -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator.unitaryFlow_derivative
#print axioms RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup.unitaryFlow_add
#print axioms RecognitionPhysics.Derivation.Foundation.NativePostingSourceFluxNormalization.absolute_unit_remains_free

/- Vacuum, coherent ground states and coupled fields -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalProductDensity.creatorProducts_span_dense
#print axioms RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum.freeEnergy_kernel_iff
#print axioms RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround.exists_normalized_ground
#print axioms RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian.diagonalPlusBounded_isSelfAdjoint

/- Measurements and operator algebras -/
#print axioms RecognitionPhysics.Derivation.Quantum.CHSH.symm_invol_rotate
#print axioms RecognitionPhysics.Derivation.Quantum.CHSH.symm_invol_rotate_iff_anticomm
#print axioms RecognitionPhysics.Derivation.Quantum.CubeExactMatrixReachability.unitary_mem_of_full_tangent
#print axioms RecognitionPhysics.Derivation.Quantum.CubeSpecialUnitaryLog.specialUnitaryLogarithms
#print axioms RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.maximal_canonical_commutator
#print axioms RecognitionPhysics.Derivation.Quantum.OpenPosting.thirdOrder_single_record
#print axioms RecognitionPhysics.Derivation.Quantum.TwoChannelLieClosure.mem_twoChannelAlgebra_iff

/- What the calibration determines -/
#print axioms RecognitionPhysics.Derivation.Cost.FunctionalEquation.composition_logCurvature_forces_jcost_unconditional
#print axioms RecognitionPhysics.Derivation.Cost.uniform_split_cheapest
#print axioms RecognitionPhysics.Derivation.Cost.Ndim.zero_cost_iff_aggregate_one
#print axioms RecognitionPhysics.Derivation.Cost.Ndim.quadraticHessian_eq

/- Mode locality and joint measurements -/
#print axioms RecognitionPhysics.Derivation.Foundation.BornRuleForcing.modeLocal_born_unique
#print axioms RecognitionPhysics.Derivation.Foundation.BornRuleForcing.mode_locality_load_bearing
#print axioms RecognitionPhysics.Derivation.Foundation.BornLawCarrierScope.count_of_countable_reading
#print axioms RecognitionPhysics.Derivation.Foundation.JointReadingIsCommuting.symmetricInvolutions_admitsJointReading_iff_comm
#print axioms RecognitionPhysics.Derivation.Foundation.JointReadingIsCommuting.joint_reading_separates
#print axioms RecognitionPhysics.Derivation.Verification.TwoOutcomeBorn.P_cos_eq
#print axioms RecognitionPhysics.Derivation.Verification.TwoOutcomeBorn.P_sin_eq

/- From occupation sectors to field operators -/
#print axioms RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram.exponentialVector_inner
#print axioms RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality.exponentialSectors_span_dense
#print axioms RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality.fullWeyl_comp
#print axioms RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeGround.exists_normalized_ground_of_number_coercivity
#print axioms RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointProductLimit.bounded_dense_tendsto

/- An inverse coupling and the limits of normalization -/
#print axioms RecognitionPhysics.Derivation.Constants.alphaInv_model_bounds
#print axioms RecognitionPhysics.Derivation.Constants.alphaInv_model_exceeds_supplied_references
#print axioms RecognitionPhysics.Derivation.Constants.AlphaExponentialForm.constant_log_derivative_uniqueness
#print axioms RecognitionPhysics.Derivation.Constants.GapWeight.ProjectionEquality.normalized_eight_energy
#print axioms RecognitionPhysics.Derivation.Constants.GapWeight.ProjectionEquality.w8_projection_equality
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaGamma.alphaInv_irreducible_under_closure
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaGamma.stable_closure_cannot_pin
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.StrengthIdentificationTarget.physicalAlphaClosureTarget_iff
#print axioms RecognitionPhysics.Derivation.Constants.DimensionMatrix.dimMatrix_det
#print axioms RecognitionPhysics.Derivation.Constants.EnergyCalibrationTarget.joules_need_calibration
#print axioms RecognitionPhysics.Derivation.Constants.EulerMascheroni.gamma_ne_zero

/- Arithmetic, calibration and the limits of a description -/
#print axioms RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DistinctionNat.equivNat
#print axioms RecognitionPhysics.Derivation.Foundation.UniversalForcing.peanoEquiv_unique
#print axioms RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Calibration.calibration_is_the_only_hypothesis_pinning_J
#print axioms RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation.rcl_is_scale_free_counted_once_logic_on_positive_ratios
#print axioms RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.GenerableReal.display_exceeds_generation
#print axioms RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.FiniteCertificateTransfer.no_sound_faithful_certification_of_reals
#print axioms RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.ModelTheoryNonForcing.real_first_order_underdetermined
#print axioms RecognitionPhysics.Derivation.Foundation.HierarchyForcing.hierarchy_forced_gives_phi
#print axioms RecognitionPhysics.Derivation.Foundation.HierarchyRealizationObstruction.closedFramework_does_not_force_realizedHierarchy_fields

/- Geometry and propagation -/
#print axioms RecognitionPhysics.Derivation.Foundation.SingularSphereGeometry.sphere_dim_eq_of_homotopyEquiv
#print axioms RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.screened_comparison
#print axioms RecognitionPhysics.Derivation.Foundation.PostingSpread.one_cell_run_width
#print axioms RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.long_wave_dispersion
#print axioms RecognitionPhysics.Derivation.Foundation.TurningKept.quart_not_round

/- Corrections and calibration -/
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.corrected_at_loadFor
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.seam_candidate_fails
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict.closingLoad_between
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict.no_signed_integer_seam_count_closes
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict.miss_band
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeamGrammarVerdict.miss_exceeds_codata_window
#print axioms RecognitionPhysics.Derivation.Constants.HartreeRydbergScoreCard.row_hartree_over_rest_bracket
#print axioms RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedDepthExclusion.all_depths_miss
#print axioms RecognitionPhysics.Derivation.Constants.MassRungComparison.suppliedRatio_between_powers
#print axioms RecognitionPhysics.Derivation.Constants.MassRungComparison.suppliedRatio_ne_ladder_ratio

/- Atomic variational energies -/
#print axioms RecognitionPhysics.Derivation.Foundation.HydrogenUpperBound.hydrogen_ground_eq
#print axioms RecognitionPhysics.Derivation.Foundation.HydrogenGapRadial.radial_gap
#print axioms RecognitionPhysics.Derivation.Foundation.HeliumBoundedBelow.helium_ground_ge
#print axioms RecognitionPhysics.Derivation.Foundation.HeliumBoundedBelow.helium_ground_le
#print axioms RecognitionPhysics.Derivation.Foundation.HeliumTrial13.trial_numerator
#print axioms RecognitionPhysics.Derivation.Foundation.HeliumTrial13.planted_negative
#print axioms RecognitionPhysics.Derivation.Foundation.HeliumUpper.helium_upper

/- Dimensions and symmetry -/
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialOrientationMemory.dimension_three
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialRotationBracket.nonzero_equivariant_bracket_forces_three
#print axioms RecognitionPhysics.Derivation.Foundation.MaxwellLocalExchange.reciprocal_three_dimensional_witness

/- Transforms, covariance and uniformity -/
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyIntegral.cauchyCosine_integral
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonTaylorCancellation.gaussian_cosh_pow_sinh_sine_integral_zero
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeThetaEnvelope.integrableOn_yorTheta_inverse_moment
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianSupport.gaussian_full_support
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonGaussianLinearIndependence.gaussian_linear_images_independent
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonPrecisionLocalityObstruction.surrogate_distance_ge_one_sixteenth
#print axioms RecognitionPhysics.Derivation.Foundation.WilsonCommonPathSupremum.no_volume_independent_bound

/- Time, energy and standards -/
#print axioms RecognitionPhysics.Derivation.Constants.DimensionLattice.integer_powers_iff
#print axioms RecognitionPhysics.Derivation.Constants.DimensionLattice.minimal_positive_power
#print axioms RecognitionPhysics.Derivation.Constants.CalibrationIdentification.energy_table_iff
#print axioms RecognitionPhysics.Derivation.Constants.CalibrationInvariants.ratio_invariant_iff
#print axioms RecognitionPhysics.Derivation.Constants.ScaleReconstruction.unique_scales
#print axioms RecognitionPhysics.Derivation.Constants.ScaleReconstruction.canonical_tick_excludes_unscaled_match
#print axioms RecognitionPhysics.Derivation.Constants.NormalizationCalibration.canonical_tick_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorIndependence.pair_injective_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorIndependence.unique_positive_readings
#print axioms RecognitionPhysics.Derivation.Constants.AnchorUncertainty.sharp_bound
#print axioms RecognitionPhysics.Derivation.Constants.AnchorUncertainty.sharp_time_bound
#print axioms RecognitionPhysics.Derivation.Constants.DisplayAgreement.no_absolute_bound
#print axioms RecognitionPhysics.Derivation.Constants.DisplayAgreement.anchored_bound
#print axioms RecognitionPhysics.Derivation.Constants.UnitQuotient.unique_speed_function
#print axioms RecognitionPhysics.Derivation.Constants.ThermalCalibration.thermal_match_iff

/- Physical interpretation and dimensionless ratios -/
#print axioms RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility.exact_pair_exists
#print axioms RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility.exact_pair_forces_tick
#print axioms RecognitionPhysics.Derivation.Constants.NativeScaleCompatibility.sharp_fixed_tick_error
#print axioms RecognitionPhysics.Derivation.Constants.ElectronScaleTest.exact_calibration_mass_interval
#print axioms RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant.calibration_cancels
#print axioms RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant.native_interval
#print axioms RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant.reference_interval
#print axioms RecognitionPhysics.Derivation.Constants.ElectronGravityInvariant.no_joint_calibration
#print axioms RecognitionPhysics.Derivation.Constants.ElectronRungExclusion.best_rung
#print axioms RecognitionPhysics.Derivation.Constants.ElectronRungExclusion.no_choice_of_rung
#print axioms RecognitionPhysics.Derivation.Constants.ElectronUnitConventions.no_counted_calibration
#print axioms RecognitionPhysics.Derivation.Constants.MassLadderResiduals.proton_electron_best
#print axioms RecognitionPhysics.Derivation.Constants.MassLadderResiduals.electron_muon_best
#print axioms RecognitionPhysics.Derivation.Constants.MassLadderResiduals.no_common_ladder

/- Inverse coupling formulas and their inputs -/
#print axioms RecognitionPhysics.Derivation.Constants.AlphaInputIntervals.exponential_interval
#print axioms RecognitionPhysics.Derivation.Constants.AlphaFormulaResiduals.opposite_signs
#print axioms RecognitionPhysics.Derivation.Constants.AlphaFormulaResiduals.signed_width_intervals
#print axioms RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom.any_limit_after_prefix
#print axioms RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom.distinct_limit_with_same_prefix
#print axioms RecognitionPhysics.Derivation.Constants.FineStructureJointFit.unit_width_iff
#print axioms RecognitionPhysics.Derivation.Constants.FineStructureJointFit.sharp_joint_fit
#print axioms RecognitionPhysics.Derivation.Constants.FineStructureJointFit.least_joint_width

/- Binary decisions and exact quantum recovery -/
#print axioms RecognitionPhysics.Derivation.Quantum.CommonBlock.common_plane
#print axioms RecognitionPhysics.Derivation.Quantum.CommonBlock.common_projection
#print axioms RecognitionPhysics.Derivation.Quantum.SharpDephasing.dephase_perfect
#print axioms RecognitionPhysics.Derivation.Quantum.SharpDephasing.dephase_irreversible
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCriterion.sharp_counterexample
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCriterion.dephasing_criterion
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCriterion.recovery_iff
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.tests_scalar_joint_commutant
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_decisions_fullRecovery
#print axioms RecognitionPhysics.Derivation.Quantum.SharpMinimum.pair_counterexample
#print axioms RecognitionPhysics.Derivation.Quantum.SharpMinimum.exact_minimum
#print axioms RecognitionPhysics.Derivation.Quantum.ErasedDecision.erased_pair
#print axioms RecognitionPhysics.Derivation.Quantum.ErasedDecision.loss_witness
#print axioms RecognitionPhysics.Derivation.Quantum.ErasedDecision.pair_loses_decision

/- Inverse coupling and geometric corrections -/
#print axioms RecognitionPhysics.Derivation.Constants.LoopRateLaw.unique_rate
#print axioms RecognitionPhysics.Derivation.Constants.LoopRateCalibration.measured_root
#print axioms RecognitionPhysics.Derivation.Constants.LoopRateCalibration.kinematic_root
#print axioms RecognitionPhysics.Derivation.Constants.LoopRateCalibration.fit_requires
#print axioms RecognitionPhysics.Derivation.Constants.LoopRateCalibration.three_reported_rates_fail
#print axioms RecognitionPhysics.Derivation.Constants.SeamWeightIntervals.required_weight
#print axioms RecognitionPhysics.Derivation.Constants.SeamDepthOptima.all_maps_minimum
#print axioms RecognitionPhysics.Derivation.Constants.SeamDepthOptima.seed_minimum
#print axioms RecognitionPhysics.Derivation.Constants.SeamDepthOptima.twelve_error
#print axioms RecognitionPhysics.Derivation.Constants.SeamDepthOptima.seed_error
#print axioms RecognitionPhysics.Derivation.Constants.SeamGeometryComparisons.stated_geometry_errors
#print axioms RecognitionPhysics.Derivation.Constants.SeamGeometryComparisons.needed_shift
#print axioms RecognitionPhysics.Derivation.Constants.FiniteCorrectionFreedom.tiny_symmetric_completion

/- Shared inputs and dimensional conversions -/
#print axioms RecognitionPhysics.Derivation.Constants.AtomicRatioCalibration.common_factor
#print axioms RecognitionPhysics.Derivation.Constants.AtomicRatioCalibration.ratio_errors
#print axioms RecognitionPhysics.Derivation.Constants.AtomicRatioCalibration.direct_ratio_errors
#print axioms RecognitionPhysics.Derivation.Constants.MassMeasurementPaths.electron_rounding
#print axioms RecognitionPhysics.Derivation.Constants.MassMeasurementPaths.ratios_within_tenth
#print axioms RecognitionPhysics.Derivation.Constants.MassMeasurementPaths.ladder_errors
#print axioms RecognitionPhysics.Derivation.Constants.NativeNumericalRelations.strong_coefficient
#print axioms RecognitionPhysics.Derivation.Constants.NativeNumericalRelations.gravity_interval
#print axioms RecognitionPhysics.Derivation.Constants.NativeNumericalRelations.strong_interval
#print axioms RecognitionPhysics.Derivation.Constants.NativeNumericalRelations.gauge_interval
#print axioms RecognitionPhysics.Derivation.Constants.NativeNumericalRelations.display_interval

/- Comparison with one reference and finite resolution -/
#print axioms RecognitionPhysics.Foundation.ObservableComparisons.no_reversal_iff
#print axioms RecognitionPhysics.Foundation.ObservableComparisons.comparisons_iff_similarity
#print axioms RecognitionPhysics.Foundation.ObservableComparisons.comparisons_iff_additive_realization
#print axioms RecognitionPhysics.Foundation.ObservableComparisons.golden_from_reports
#print axioms RecognitionPhysics.Foundation.ComparisonResolution.relative_resolution
#print axioms RecognitionPhysics.Foundation.ComparisonResolution.finite_counterexample

/- Which properties of the apparatus suffice -/
#print axioms RecognitionPhysics.Foundation.OppositeResiduals.balance_iff
#print axioms RecognitionPhysics.Foundation.OppositeResiduals.normalized_meter
#print axioms RecognitionPhysics.Foundation.OppositeResiduals.reports_iff
#print axioms RecognitionPhysics.Foundation.OppositeResiduals.native_instance
#print axioms RecognitionPhysics.Foundation.OppositeResiduals.native_reports

/- Two disjoint embedded circles -/
#print axioms RecognitionPhysics.Foundation.LinkedCircles.core_split
#print axioms RecognitionPhysics.Foundation.LinkedCircles.three_has_pair
#print axioms RecognitionPhysics.Foundation.LinkedCircles.pair_iff_detector
#print axioms RecognitionPhysics.Foundation.LinkedCircles.pair_iff_three

/- When local reports fit together -/
#print axioms RecognitionPhysics.Derivation.Exchange.LocalOrder.ranked_of_realizes
#print axioms RecognitionPhysics.Derivation.Exchange.CommonFront.common_front
#print axioms RecognitionPhysics.Derivation.Exchange.SharedHistory.realizable_iff
#print axioms RecognitionPhysics.Derivation.Exchange.SharedHistory.one_class
#print axioms RecognitionPhysics.Derivation.Exchange.CircularReports.pair_agreement_insufficient

/- Balances inside a region -/
#print axioms RecognitionPhysics.Derivation.Exchange.BoundaryTransfers.whole
#print axioms RecognitionPhysics.Derivation.Exchange.BoundaryTransfers.retained_balance
#print axioms RecognitionPhysics.Derivation.Exchange.BoundaryTransfers.retained_equiv
#print axioms RecognitionPhysics.Derivation.Exchange.BoundaryTransfers.flux_union

/- Order and evolution -/
#print axioms RecognitionPhysics.Derivation.Exchange.EventEvolution.local_order_iff
#print axioms RecognitionPhysics.Derivation.Exchange.EventEvolution.reversible
#print axioms RecognitionPhysics.Derivation.Exchange.EventEvolution.updates_independent
#print axioms RecognitionPhysics.Derivation.Exchange.UnitaryEvents.same_output
#print axioms RecognitionPhysics.Derivation.Exchange.UnitaryEvents.adjoint_reverse
#print axioms RecognitionPhysics.Derivation.Exchange.UnitaryEvents.overlap_history
#print axioms RecognitionPhysics.Derivation.Exchange.UnitaryEvents.total_weight
#print axioms RecognitionPhysics.Derivation.Exchange.SharedCoordinate.orthogonal
#print axioms RecognitionPhysics.Derivation.Exchange.SharedCoordinate.not_independent

/- Finite experiments that distinguish histories -/
#print axioms RecognitionPhysics.Derivation.Exchange.WordPermutations.detects
#print axioms RecognitionPhysics.Derivation.Exchange.FiniteObservation.separates_iff
#print axioms RecognitionPhysics.Derivation.Exchange.FiniteObservation.all_reversible_iff
#print axioms RecognitionPhysics.Derivation.Exchange.OrthogonalObservation.orthogonal_iff

/- How many cell boundaries can occur? -/
#print axioms RecognitionPhysics.Derivation.Holography.CellCoordinates.coordinates
#print axioms RecognitionPhysics.Derivation.Holography.ChainRecords.image_iff
#print axioms RecognitionPhysics.Derivation.Holography.ChainRecords.every_layer_readable
#print axioms RecognitionPhysics.Derivation.Holography.ChainRecords.image_card
#print axioms RecognitionPhysics.Derivation.Holography.ChainRecords.fiber_card
#print axioms RecognitionPhysics.Derivation.Holography.IndependentReadings.independent_eq
#print axioms RecognitionPhysics.Derivation.Holography.ChainSeams.every_profile
#print axioms RecognitionPhysics.Derivation.Holography.ChainSeams.records_per_profile
#print axioms RecognitionPhysics.Derivation.Holography.ChainSeams.chains_per_profile

/- Two cells with one shared face -/
#print axioms RecognitionPhysics.Derivation.Holography.PairCoordinates.asList_external
#print axioms RecognitionPhysics.Derivation.Holography.PairCoordinates.seam_exact
#print axioms RecognitionPhysics.Derivation.Holography.PairRecords.image_exact
#print axioms RecognitionPhysics.Derivation.Holography.PairRecords.record_count
#print axioms RecognitionPhysics.Derivation.Holography.PairRecords.fiber_count
#print axioms RecognitionPhysics.Derivation.Holography.PairRecords.empty_fiber
#print axioms RecognitionPhysics.Derivation.Holography.IndependentReadings.sevenReadings_eq
#print axioms RecognitionPhysics.Derivation.Holography.IndependentReadings.pairBits_eq
#print axioms RecognitionPhysics.Derivation.Holography.PairSeams.seam_equations
#print axioms RecognitionPhysics.Derivation.Holography.PairSeams.records_per_seam
#print axioms RecognitionPhysics.Derivation.Holography.PairSeams.states_per_seam

/- When can one change of units explain every reading? -/
#print axioms RecognitionPhysics.Derivation.Constants.UnitEquivalence.finite_classification
#print axioms RecognitionPhysics.Derivation.Constants.UnitEquivalence.finite_factorization
#print axioms RecognitionPhysics.Derivation.Constants.UnitSign.signed_finite
#print axioms RecognitionPhysics.Derivation.Constants.UnitSign.all_zero
#print axioms RecognitionPhysics.Derivation.Constants.UnitCalibration.free_iff
#print axioms RecognitionPhysics.Derivation.Constants.UnitCalibration.fixed_iff
#print axioms RecognitionPhysics.Derivation.Constants.UnitRecovery.calibration_injective
#print axioms RecognitionPhysics.Derivation.Constants.UnitRecovery.movable_unit
#print axioms RecognitionPhysics.Derivation.Constants.GravitationalRatio.free_quartet
#print axioms RecognitionPhysics.Derivation.Constants.GravitationalRatio.fixed_quartet

/- Which parameters can be identified? -/
#print axioms RecognitionPhysics.Derivation.Constants.JointFeasibility.possible_iff_products
#print axioms RecognitionPhysics.Derivation.Constants.ParameterContrast.recover
#print axioms RecognitionPhysics.Derivation.Constants.ParameterIdentifiability.ambiguity
#print axioms RecognitionPhysics.Derivation.Constants.ParameterIdentifiability.identifies_iff
#print axioms RecognitionPhysics.Derivation.Constants.ParameterIdentifiability.jointly_iff
#print axioms RecognitionPhysics.Derivation.Constants.FiniteParameterTests.finite_fit_criterion
#print axioms RecognitionPhysics.Derivation.Constants.PhysicalTableSelection.all_fits_selection
#print axioms RecognitionPhysics.Derivation.Constants.PhysicalTableSelection.finite_physical_criterion

/- Mass squares determined by differences and an endpoint -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay.matches_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay.possible_gaps
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal.identifies_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoEndpointInterval.known_range
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange.offset_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownWeights.unknown_unique_exact
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapIntervals.interval_gaps_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoIntervalWitnesses.pinned_exact
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility.joint_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility.mass_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUncalibratedIntervals.uncalibrated_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoErrorBounds.sharp
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoSharedData.sharp_diameter

/- Exact bounds on a sum of three masses -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum.finite_options
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum.joint_sum_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum.no_upper_bound
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassSum.unknown_sum_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassExample.individual_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassExample.incompatible_corners
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassExample.example_sum_iff

/- One pair of parameters for four comparison rows -/
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopRows.recenter
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopRows.fits_iff
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopEnvelope.sharp_width
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopStrength.shared_minimum
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopStrength.optimal_strengths
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopStrength.one_width_strengths
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopStrength.integer_minimum
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopStrength.unit_strength_width
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopPerturbation.refit_iff
#print axioms RecognitionPhysics.Derivation.Constants.FourLoopPerturbation.one_width_margin

/- Calibrated sharp decisions and exact recovery -/
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.passes_perfect
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.full_access_iff
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.indistinguishable_channel
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.forces_iff
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.full_access_feasible
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.sizes_eq
#print axioms RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum.exact_minimum

/- How accurate must the scores be? -/
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.compare_channels
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.positive_gap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.recover_of_gap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.fixed_family_stability
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.compress
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStability.fixed_dimension_stability
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier.tests_scalar
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier.exact_scores
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier.fixed_loss
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier.channel_irreversible
#print axioms RecognitionPhysics.Derivation.Quantum.SharpStabilityBarrier.no_uniform_stability

/- Which count readings admit one common calibration? -/
#print axioms RecognitionPhysics.Derivation.Foundation.CountBrackets.ordered_bracketed
#print axioms RecognitionPhysics.Derivation.Foundation.CountBrackets.extend_band
#print axioms RecognitionPhysics.Derivation.Foundation.LiteralCalibration.exact_iff_bracketed
#print axioms RecognitionPhysics.Derivation.Foundation.LiteralCalibration.exact_iff_ordered
#print axioms RecognitionPhysics.Derivation.Foundation.LiteralCalibration.normalized_by_two
#print axioms RecognitionPhysics.Derivation.Foundation.CalibrationBand.varying_iff
#print axioms RecognitionPhysics.Derivation.Foundation.SharedCalibration.least_gain
#print axioms RecognitionPhysics.Derivation.Foundation.SharedCalibration.shared_iff
#print axioms RecognitionPhysics.Derivation.Foundation.GainCounterexample.varying_without_shared
#print axioms RecognitionPhysics.Derivation.Foundation.CalibrationExtremes.radius_iff

/- Thresholds for the golden ratio -/
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenThreshold.golden_above
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenThresholdCounterexample.lower_threshold_fails
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenThresholdCounterexample.sound_iff
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenVisibility.golden_cost
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenVisibility.golden_visibility
#print axioms RecognitionPhysics.Derivation.Foundation.GoldenVisibility.golden_iff_above
#print axioms RecognitionPhysics.Derivation.Foundation.UnseenGoldenJoin.bracketed_iff
#print axioms RecognitionPhysics.Derivation.Foundation.UnseenGoldenJoin.missed_join

/- How large is the smallest local register? -/
#print axioms RecognitionPhysics.Derivation.Exchange.RegisterCapacity.capacity_sum
#print axioms RecognitionPhysics.Derivation.Exchange.RegisterCapacity.exact_cost
#print axioms RecognitionPhysics.Derivation.Exchange.RegisterCapacity.full_cycle
#print axioms RecognitionPhysics.Derivation.Exchange.RegisterCapacity.no_finite_code
#print axioms RecognitionPhysics.Derivation.Exchange.IncidentWords.letters_card
#print axioms RecognitionPhysics.Derivation.Exchange.LocalCapacity.lower_at
#print axioms RecognitionPhysics.Derivation.Exchange.LocalCapacity.attained
#print axioms RecognitionPhysics.Derivation.Exchange.LocalCapacity.state_card
#print axioms RecognitionPhysics.Derivation.Exchange.UniformObservation.distinguish
#print axioms RecognitionPhysics.Derivation.Exchange.UniformUnitary.single_observer

/- A single observer for all bounded histories -/
#print axioms RecognitionPhysics.Derivation.Exchange.JointCycle.next_injective
#print axioms RecognitionPhysics.Derivation.Exchange.RealizableReports.peel
#print axioms RecognitionPhysics.Derivation.Exchange.TracePermutation.perm_commutes
#print axioms RecognitionPhysics.Derivation.Exchange.TracePermutation.step_on_view
#print axioms RecognitionPhysics.Derivation.Exchange.TraceCapacity.arbitrary_code_lower
#print axioms RecognitionPhysics.Derivation.Exchange.TraceCapacity.all_states
#print axioms RecognitionPhysics.Derivation.Exchange.ObservationDimension.orthogonal_bound
#print axioms RecognitionPhysics.Derivation.Exchange.ObservationDimension.minimum
#print axioms RecognitionPhysics.Derivation.Exchange.ObservationDimension.fixed_dimension_fails
#print axioms RecognitionPhysics.Derivation.Exchange.JointSize.local_lower
#print axioms RecognitionPhysics.Derivation.Exchange.JointSize.strict_upper
#print axioms RecognitionPhysics.Derivation.Exchange.JointSize.two_people
#print axioms RecognitionPhysics.Derivation.Exchange.JointSize.seven_of_forty_nine

/- Which mass values can one scale fit? -/
#print axioms RecognitionPhysics.Derivation.Constants.MassShape.numeric
#print axioms RecognitionPhysics.Derivation.Constants.MassTriplet.rigidity
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleOptimum.optimal_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleOptimum.free_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity.identity
#print axioms RecognitionPhysics.Derivation.Constants.MassCalibrationRatios.free_lower
#print axioms RecognitionPhysics.Derivation.Constants.MassAnchorCost.feasible_iff

/- How do the nominal inputs constrain the fit? -/
#print axioms RecognitionPhysics.Derivation.Constants.MassBudget.threshold_bounds
#print axioms RecognitionPhysics.Derivation.Constants.MassBudgetProton.lower_rungs
#print axioms RecognitionPhysics.Derivation.Constants.MassBudgetWinner.edge_unique
#print axioms RecognitionPhysics.Derivation.Constants.MassBudgetWinner.minimizer
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontier.achievable_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontier.strict_tradeoff
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontier.floor_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontier.common_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontierBounds.nominal_bounds
#print axioms RecognitionPhysics.Derivation.Constants.MassFrontierBounds.exact_anchors

/- What follows from putting the electron at two? -/
#print axioms RecognitionPhysics.Derivation.Constants.MassAssignment.exact_feasibility
#print axioms RecognitionPhysics.Derivation.Constants.MassAssignmentNominal.nominal_bounds
#print axioms RecognitionPhysics.Derivation.Constants.MassAssignmentNominal.nominal_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassTargetCeiling.upper
#print axioms RecognitionPhysics.Derivation.Constants.MassTargetCeiling.attains
#print axioms RecognitionPhysics.Derivation.Constants.MassAssignmentBounds.minimum_anchor
#print axioms RecognitionPhysics.Derivation.Constants.MassAssignmentCommon.fixed_threshold

/- How large can the recovery error be? -/
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.polar_decoder
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.polar_commutator
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.test_error
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.exists_gap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.mass_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.decoder_complete
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.reference_variation
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.decoder_joint
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.residual_error
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.universal_decoder
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.gap_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SharpRate.scalar_commutant_rate

/- When does recovery error equal the score deficit? -/
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.exact_forcing
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.channel_formula
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.score_maximum
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.lower_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.upper_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.least_error
#print axioms RecognitionPhysics.Derivation.Quantum.SharpOrder.exact_order

/- Effects on participants and on their shared resources -/
#print axioms RecognitionPhysics.Derivation.Economics.ConsumptionCapacity.greatest
#print axioms RecognitionPhysics.Derivation.Economics.StockCalibration.canonical
#print axioms RecognitionPhysics.Derivation.Economics.StockCalibration.recover_offset
#print axioms RecognitionPhysics.Derivation.Economics.MutualBonds.harm_eq
#print axioms RecognitionPhysics.Derivation.Economics.ResourceLedger.realizes
#print axioms RecognitionPhysics.Derivation.Economics.ResourceLedger.total_change
#print axioms RecognitionPhysics.Derivation.Economics.CapacityComparison.harm_iff
#print axioms RecognitionPhysics.Derivation.Economics.CapacityReading.total_once
#print axioms RecognitionPhysics.Derivation.Economics.CapacityReading.timing
#print axioms RecognitionPhysics.Derivation.Economics.Appropriation.loses_option
#print axioms RecognitionPhysics.Derivation.Economics.Appropriation.cost_change
#print axioms RecognitionPhysics.Derivation.Economics.Appropriation.aggregate_and_local

/- Which actions remain possible? -/
#print axioms RecognitionPhysics.Derivation.Economics.ResourceTests.repeated
#print axioms RecognitionPhysics.Derivation.Economics.ResourceOrder.included_iff
#print axioms RecognitionPhysics.Derivation.Economics.SharedResource.material_split
#print axioms RecognitionPhysics.Derivation.Economics.SharedResource.conservation
#print axioms RecognitionPhysics.Derivation.Economics.Attainable.exactly
#print axioms RecognitionPhysics.Derivation.Economics.Attainable.all_by_one
#print axioms RecognitionPhysics.Derivation.Economics.SixReadings.minimum
#print axioms RecognitionPhysics.Derivation.Economics.OpportunityLedger.complete
#print axioms RecognitionPhysics.Derivation.Economics.OpportunityLedger.equality
#print axioms RecognitionPhysics.Derivation.Economics.OpportunityLedger.forced_strain
#print axioms RecognitionPhysics.Derivation.Economics.AvailableAction.accept_iff
#print axioms RecognitionPhysics.Derivation.Economics.OpportunityChange.step
#print axioms RecognitionPhysics.Derivation.Economics.PhysicalUpdate.step_eq
#print axioms RecognitionPhysics.Derivation.Economics.PhysicalUpdate.run_iff
#print axioms RecognitionPhysics.Derivation.Economics.UnusableResources.exact_set
#print axioms RecognitionPhysics.Derivation.Economics.UnusableResources.no_material_readout

/- What forces the covariant divergence of the Einstein tensor to vanish? -/
#print axioms RecognitionPhysics.Physics.Gravity.ConnectionCurvature.curvature_entry
#print axioms RecognitionPhysics.Physics.Gravity.ConnectionCurvature.exterior_cyclic
#print axioms RecognitionPhysics.Physics.Gravity.RaisedCurvature.raised_skew
#print axioms RecognitionPhysics.Physics.Gravity.CyclicDerivative.bianchi
#print axioms RecognitionPhysics.Physics.Gravity.CurvatureContraction.contract
#print axioms RecognitionPhysics.Physics.Gravity.ContractedBianchi.ricci_divergence
#print axioms RecognitionPhysics.Physics.Gravity.EinsteinConservation.contracted_bianchi
#print axioms RecognitionPhysics.Physics.Gravity.EinsteinFactor.constant

/- Which variations leave the cosmological constant undetermined? -/
#print axioms RecognitionPhysics.Physics.Gravity.TraceFreeTests.volume_iff
#print axioms RecognitionPhysics.Physics.Gravity.TraceFreeStationarity.stationary_iff
#print axioms RecognitionPhysics.Physics.Gravity.VolumeVariation.derivative
#print axioms RecognitionPhysics.Physics.Gravity.VolumeDirection.global_trace_iff
#print axioms RecognitionPhysics.Physics.Gravity.VolumeDirection.exists_test
#print axioms RecognitionPhysics.Physics.Gravity.VolumeDirection.one_more
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalAction.first_variation
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalAction.integrated_volume_iff

/- Which metrics are stationary for a shifted action? -/
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalEquation.ricci_iff
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalEquation.einstein_iff
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalEquation.unique_shift
#print axioms RecognitionPhysics.Physics.Gravity.ExponentialConnection.connection
#print axioms RecognitionPhysics.Physics.Gravity.ExponentialCurvature.curvature
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalExample.proportional
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalExample.strict_example
#print axioms RecognitionPhysics.Physics.Gravity.CosmologicalEquation.every_shift

/- How much qubit information do the X and Z tests preserve? -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.tests_sharp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.gap_one
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.gap_optimal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.paired_gram
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.twice_deficit
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.damp_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.damp_ground
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.damp_excited
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.damp_scores
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.recovery_floor
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.damping_obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.least_factor
#print axioms RecognitionPhysics.Derivation.Quantum.QubitConstant.one_impossible

/- Which entries matter, and when do equal observations determine them? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.readout_eq_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.decode_representative
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.decode_eq_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.full_selection_iff_agreement
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.selection_by_entries
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.selection_on_fibers_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.selection_of_inclusion
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.failure_of_realizations

/- What does independent variation of the blocks imply? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.spectrum_assemble
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.mixing_assemble
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.assemble_parts
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.eq_by_parts
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.completed
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.completion_exists
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.selection_by_blocks

/- What determines a spectrum and the phases for each type? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.spectral_criterion
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.spectral_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.unrestricted_minimum
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.spectral_unique_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.phase_witness
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.phase_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.phase_missing
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.phase_unique_iff

/- How many tests does the independent model require? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.selection_split
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.selection_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.finite_products

/- What can change while all these readings agree? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.mass_freedom
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.distinct_mass_witness
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.phase_freedom
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.gaps_alone
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.sm_freedom
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.equal_columns
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.Readings.simultaneous_freedom

/- Which hypotheses suffice when physical constraints couple the blocks? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.massData_injective
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.sm_pair_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.pair_iff_agree
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.family_selection
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables.uniform_recovery_iff

/- Which calibrations meet the three targets, and what is the smallest common tolerance? -/
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.tick_pos
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.action_pos
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.gravity_pos
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.balance_pos
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.balance_lt_one
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.product
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.tick_eq_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.pair_ext
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.triple_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.action_tick_unique
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.gravity_tick_unique
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.Band.positive
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.product_band
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.tick_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.three_bands
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.balanced_at_tick
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.anchor_le
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.error_bound
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.error_equality
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.tick_upper
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.sharp_tick_allowance
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.joint_identity
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.joint_interval
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.joint_bound
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.joint_equality
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.unique_minimum
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.tolerance_iff

/- How many calibration rows suffice to detect incompatible targets? -/
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.passes_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.convex_strip
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.common_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.finite_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.native_passes
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.native_table_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.nominal_passes
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.two_insufficient

/- When do endpoint comparisons alone determine feasibility and uniqueness? -/
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.lower_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.upper_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.flat_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.admissible_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.extreme
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.bounds_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.bounds_unique_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.direct_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.paired_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.projection_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.plane_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.strip_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.fits_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.time_range
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.energy_range
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.feasibility_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.identified_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointCalibration.finite_endpoint_test

/- How do branch amplitudes give the probability of a binary outcome? -/
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.complete_singleton
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.padded_sq
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.ReadLaw.born
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.branch_energy
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.preparation
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.selectors
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.read_eq_effect
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.density_of_preparation
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.density_iff_amplitudes
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.effect_of_selectors
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.effect_iff_selectors
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.binary_probabilities

/- Which branch scores certify recovery with every finite reference? -/
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.branchScores_eq
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.data_iff
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.full_recovery
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.quantitative_recovery
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.exists_reading
#print axioms RecognitionPhysics.Derivation.Quantum.BornBridge.branch_criterion

/- When do rational observations determine every positive reading? -/
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.geometric_iff
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.exp_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.cost_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.affine_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.bounded_of_continuous
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.affine_cap
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.transport_cap
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dyadic
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.scaled_deviation
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.local_deviation
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.choose_depth
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.oscillation
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.continuous_midpoints
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.count_near
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.extend_envelope
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.count_error
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.interval_recovery
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.common_recovery
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.exact_iff
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.scale_by_counts

/- How sharp is the error bound, and which hypotheses matter? -/
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.invisible_functional
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.hidden_exact
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.hidden_symmetric
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.hidden_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.hidden_differs
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.cap_essential
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.midpoint_essential
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.lifted_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.sharp_upper
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dip_le
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dip_at_phi
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dip_cap
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dip_counts
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.dip_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.sharp_uniform

/- Which finite ranges can we certify, and when can we resolve the gain? -/
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.cost_width
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.log_width
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.verified_window
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.verified_cover
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.ceiling_le
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.near_certificate
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.finite_certificates
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.tail_midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.tail_continuous
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.finite_counts_insufficient
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.samples_of_counts
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.gain_separation
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.sample_overlap
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.finite_overlap
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.unbounded_cost
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.noisy_calibration_unique

/- When can the report of a golden join fall below the detection threshold? -/
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.phi_detected
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.midpoint_visibility
#print axioms RecognitionPhysics.Derivation.Foundation.MidpointReporting.midpoint_golden_iff

/- Which symmetry of an order-sensitive response forces three dimensions? -/
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.proper_turns
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.signal_iff
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.signal_entries
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.turn_entries
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.turns_force_three
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.dimension_cases
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.proper_one
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.product_one_signal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.proper_exists
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.half_turns_exist
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.plane_counterexample
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.sensitive_signal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.one_symmetric
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.sensitive_dimension
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.alternating_sensitive
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.sensitive_iff_three
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.sensitive_turns_exist

/- Which two rotations suffice to fix the form of the response? -/
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_proper
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cycle_proper
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_frame
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cycle_frame
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_square_fixed
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cross_frame
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cross_proper
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_pair
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_diagonal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spin_cycle_independent
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.scaled_cross_proper
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.scaled_cross_entry
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.from_two_rotations
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.two_rotations_iff
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.classification
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.scaled_cross_signal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.forced_alternating

/- What freedom survives a weaker symmetry test? -/
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.alternating_ext
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cyclic_cross_frame
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.postCross_apply
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.postCross_alternates
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.frame_column
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.read_postCross
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.alternating_coordinates
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.transport_iff_commute
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.turns_iff_diagonal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.independent_gains
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.uniform_output
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cycle_iff_equal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.alternating_test
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.alternating_half_turn_example
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cyclic_example
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.cycle_coordinates
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_apply
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_turns
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_cycle
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_sensitive
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_not_alternating
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.ordered_example

/- Which orientation data survive, and which descriptions select the same dimension? -/
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.polar_iff_zero
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.axial_proper
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.det_cases
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.proper_axial_three
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.axial_three_iff
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.parity_obstruction
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.encoded_orthogonal
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.encoded_det
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.reverse_dot
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.reverse_det
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.encoded_cross
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.orientation_undetermined
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.spatial_signatures
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.response_links
#print axioms RecognitionPhysics.Derivation.Foundation.SpatialLinks.one_axis_exception

/- How does the recovery bound depend on dimension? -/
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_gap
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.sharp_three
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_weighted_rate
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.deficit_bound
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_rate

/- How can small score losses coexist with unrecoverable states? -/
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_preserving
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_scores
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_losses
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_error
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_barrier
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_coefficient_lower
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_weighted_coefficient_lower

/- Which conclusions extend to odd dimensions and all dimensions above two? -/
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.OddCycle.distance_preserving
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.OddCycle.test_ranks
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.OddCycle.distance_scores
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.OddCycle.distance_losses
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.OddCycle.distance_error
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_preserving_all
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_losses_all
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.distance_error_all
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_barrier_all
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_coefficient_lower_all
#print axioms RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions.three_weighted_coefficient_lower_all

/- Which readings identify the angles and the principal phase? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.quartet_rephase
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.observe_rephase
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.quartet_im
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.mu1_square
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.sample_pack
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.polar_components
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.circle_of_match
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.reconstruction
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.identify
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.outer_range
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.edge_family
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.unique
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.product_eq
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.circle_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.product_pos
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.feasible_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.identifying_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.singular_phases
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.fit_identifying
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.interior_injective

/- What do the mixing measurements add to the full table? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.table_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.table_selection
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.electron_total
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.electron_entries
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.electron_nonneg
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.observed_pair_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.completion_test
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.modulus_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.compatible_signs
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.modulus_fiber
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.opposite_identifying
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.modulus_inverse
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.opposite_distinct
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.modulus_unique
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.two_signs
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.sign_identifies
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.incompatible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.flat_family
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.without_phase_branch
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.table_singular
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.table_opposites

/- When does recovery force one unitary step? -/
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.recovery_iff_scalarGram
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.recovery_dimension
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.square_unitary
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.recovery_iff_unitary
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.sharp_unitary_criterion
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.branch_unitary
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.Implements.interpolation
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.branch_interpolation
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.recovery_perfect
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.twoCopies_identity
#print axioms RecognitionPhysics.Derivation.Quantum.UnitaryStep.doubled_boundary

/- Which eight-mode evolutions preserve total cost? -/
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.preserves_occupied
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.one_per_row
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.PhasePermutation.cost_eq
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.nonincreasing_iff
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.fourier_increases
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.inner_representation
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.evolution_form
#print axioms RecognitionPhysics.Derivation.Quantum.ModeCost.fourier_born_boundary

/- Which length does curvature balance select? -/
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.balance_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.normalized_balance
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.golden_balance
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.ordered_lengths
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.balance_is_not_minimum
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.gravity_bridge_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.planck_ratio_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.literal_values
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.gravity_factor
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.gravity_eq_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.unique_native

/- Can a binary comparison determine the gravity coefficient? -/
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.threshold_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.threshold_preserves
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.cuts_classify
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.cut_exact_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.step_forced_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.gravity_forced_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.integer_readout_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.integer_gravity_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.real_reading_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.fits_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.shared_fit_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.triple_cut_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.nominal_excluded

/- Can two inverse-coupling series share their higher corrections? -/
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.precision_succ
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.spectral_subtraction
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.seed_difference
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.spectral_succ
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.spectral_limit
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.joint_limit_iff
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.same_limit_iff
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.separation_interval
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.prescribed_limit
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.prescribed_interval
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.no_shared_limit
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.required_tail_intervals
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.opposite_sign_still_short
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.joint_windows
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.least_radius
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.tight_values
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.no_common_window

/- What correction budget makes equal limits possible? -/
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.changed_limit_iff
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.cost_lower
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.single_limit
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.minimum_change
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.aggregate_bound
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.one_order_minimum
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.recover_stream
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.witness
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.twoTerms_discriminate
#print axioms RecognitionPhysics.Derivation.Constants.AlphaConventions.prescribed_minimum

/- What determines the time generator of a finite quantum evolution? -/
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.test_iff
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.same_of_tests
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.agreement_all
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.action_derivative
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.tests_iff_offset
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.all_references
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.identify
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.branch_tests
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.rational_obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.identifies_iff_irrational
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.invisible_turn
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.identifies_iff_scalar
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.identify_from_two
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.finite_precision
#print axioms RecognitionPhysics.Derivation.Quantum.Generator.stable

/- Which comparisons force golden scaling on one orbit? -/
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.no_universal_lift
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.pair_iff
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.adjacent_iff
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.golden_iff
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.golden_from_join
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.powers_realize
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.rational_lifts
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.rational_levels
#print axioms RecognitionPhysics.Derivation.Foundation.OrbitComparisons.rational_obstruction

/- Which numerical factor recurs in the strong, gravitational and thermal formulas? -/
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.strong_cost
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.gauge_cost
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.strong_length
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.strong_ratio_iff
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.strong_ratio
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.strong_thermal
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.thermal_separation
#print axioms RecognitionPhysics.Derivation.Constants.GoldenCoefficients.thermal_fit_iff

/- What does a fixed pair of qubit scores guarantee? -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.third_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.scores_curve
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.polar_two_scores
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.pointwise_upper
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.budget_symmetric
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.damping_lower
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.binary_floor
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.report_exists
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.report_scores
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.report_lower
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.branch_identity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.identity_recovery
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.decoder_exists
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_bisector
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_erasure
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_end
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_full_bisector
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_full_erasure
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.probe_optimum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.decoder_optimum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.binary_exact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.optimum_bounds
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.full_optimum_bounds
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.exact_full_ideal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.half_bounds
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.strict_improvement
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.deficit_range
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.full_deficit_range

/- When does a comparison law on the attained costs determine the canonical cost? -/
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.strict_above
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.nonneg
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.range_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.no_full_range
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.swap
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.same_on_range
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.formula
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.canonical_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.ledger_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.diagonal_independent
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.affinity_independent

/- What does equal cost say about two positive ratios? -/
#print axioms RecognitionPhysics.Derivation.Foundation.CostRepresentatives.fiber_iff
#print axioms RecognitionPhysics.Derivation.Foundation.CostRepresentatives.substitution
#print axioms RecognitionPhysics.Derivation.Foundation.CostRepresentatives.same_states
#print axioms RecognitionPhysics.Derivation.Foundation.CostRepresentatives.canonical_law

/- When do outcome tests and preservation of compatible states determine both measurement branches? -/
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Silent.annihilates
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Undisturbed.fixes
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.characterization
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Corner.effect
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.trace_preserving
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Corner.reference
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Corner.conditional
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Corner.read_eq_weight
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Repeatable.again
#print axioms RecognitionPhysics.Derivation.Quantum.SharpUpdate.Example.repeatability_insufficient

/- Which ledger change minimizes the cost of two bonds? -/
#print axioms RecognitionPhysics.Ethics.ConservingPair.projection
#print axioms RecognitionPhysics.Ethics.ConservingPair.unique_outcome
#print axioms RecognitionPhysics.Ethics.ConservingPair.removable_sign
#print axioms RecognitionPhysics.Ethics.ConservingPair.participant_change
#print axioms RecognitionPhysics.Ethics.ConservingPair.total_flow
#print axioms RecognitionPhysics.Ethics.ConservingPair.total_cost
#print axioms RecognitionPhysics.Ethics.ConservingPair.split_cost
#print axioms RecognitionPhysics.Ethics.ConservingPair.four_one
#print axioms RecognitionPhysics.Ethics.ConservingPair.parallel_bond

/- How do the thermal moments arise? -/
#print axioms RecognitionPhysics.Derivation.Cosmology.Radiation.moment
#print axioms RecognitionPhysics.Derivation.Cosmology.Radiation.bose_number
#print axioms RecognitionPhysics.Derivation.Cosmology.Radiation.bose_energy
#print axioms RecognitionPhysics.Derivation.Cosmology.Radiation.split
#print axioms RecognitionPhysics.Derivation.Cosmology.Radiation.fermi_energy

/- What does entropy conservation fix? -/
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.entropy_eq
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.fermi_entropy
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.balance
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.conserved_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.difference
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.tolerance_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.ratio_iff_balance
#print axioms RecognitionPhysics.Derivation.Cosmology.Bath.bounds

/- Which fermion counts give the same entropy per photon? -/
#print axioms RecognitionPhysics.Derivation.Cosmology.Degrees.balance_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.Degrees.ratio_iff_product
#print axioms RecognitionPhysics.Derivation.Cosmology.Degrees.counts_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.Degrees.attained
#print axioms RecognitionPhysics.Derivation.Cosmology.Degrees.identified

/- Which squared distances admit a Euclidean realization? -/
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.cmDetN_eq_gram
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.simplexVolumeSqN_eq_gram
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.realizable_iff_posSemidef
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.independent_realization_iff_posDef
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.Realizes.volume_pos_iff
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.cmDetN_eq_cm3
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.volume_tetrahedron
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.impossible_cubic
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.impossible_minor
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.impossible_unrealizable
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.positive_volume_insufficient

/- When does the determinant give Lebesgue volume? -/
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.volume_coordinateSimplex
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.volume_convexHull
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.Realizes.ambient_volume_criterion
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.Realizes.volume_convexHull_pos_iff
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.Realizes.simplexVolumeSqN_eq_volume_of_finrank
#print axioms RecognitionPhysics.Geometry.CayleyMengerN.Realizes.cubic_eq_volume

/- Which scale do the damped moments determine? -/
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.recover
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.moments_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.same_integrals
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.native_calibration
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.scale_family
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration.calibrated_pair

/- Which premises enter the gravity calculations? -/
#print axioms RecognitionPhysics.Derivation.Gravity.QuantumChannel.AmplitudeLinearForced.eq_zero_of_isAmplitudeLinear_isDensityOnly
#print axioms RecognitionPhysics.Gravity.SevenGaps.CompactSourcePZero.exponent_zero_of_term_dvd
#print axioms RecognitionPhysics.Gravity.SevenGaps.CompactSourcePZero.facet_split
#print axioms RecognitionPhysics.Gravity.SevenGaps.CompactSourcePZero.same_type
#print axioms RecognitionPhysics.Gravity.SevenGaps.LedgerCountedConvergence.attainment
#print axioms RecognitionPhysics.Gravity.SevenGaps.LedgerCountedConvergence.detailed_balance
#print axioms RecognitionPhysics.Gravity.SevenGaps.LedgerCountedConvergence.stationary_unique
#print axioms RecognitionPhysics.Gravity.SevenGaps.LedgerCountedConvergence.uniform_not_stationary
#print axioms RecognitionPhysics.Gravity.SevenGaps.LocalDiscreteTimeParity.axisTwo_counterexample
#print axioms RecognitionPhysics.Gravity.SevenGaps.LocalDiscreteTimeParity.axisTwo_long_wave
#print axioms RecognitionPhysics.Gravity.SevenGaps.LocalDiscreteTimeParity.diagonal_weight
#print axioms RecognitionPhysics.Gravity.SevenGaps.LocalDiscreteTimeParity.rangeOne_axisEnds
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DGravHypLinear.inv_col_bound
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DGravHypLinear.key_bound
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DMoments.mom2
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DMoments.mom4
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DPinchCauchy.integral_lin_res
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DPinchCauchy.norm_cauchy_le
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1DPinchCauchy.norm_sameSide_le
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1QuantumGaussian.gaussTwoPoint_eq_regInv
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1QuantumGaussian.norm_fresnelZ0_sq
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1QuantumGaussian.tendsto_gaussTwoPoint
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1QuantumGaussian.tendsto_gaussZ
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1StationaryPhaseFresnel.fresnelConst_polar
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1StationaryPhaseFresnel.gaussian_nonvacuous
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1StationaryPhaseFresnel.oscInt_remainder
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1StationaryPhaseFresnel.tendsto_oscInt
#print axioms RecognitionPhysics.Gravity.SevenGaps.Title1StationaryPhaseFresnel.tendsto_ratio_oscIntMB

/- Integer matrix products -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.basis_zero
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.step_0001
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.step_1023
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.basis_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeFiniteReadAlgebraTools.normalized_integer_product_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeFiniteReadAlgebraTools.integer_list_certificate_mem

/- Ten exact matrix identities -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_occupation_first_X
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_occupation_first_Z
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_occupation_second_X
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_occupation_second_Z
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_first_X
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_first_Z
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_second_X
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_second_Z
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_central_first
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_central_second

/- Independent matrix and entry proofs -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_first_Z_checked
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_second_X_checked
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_second_Z_checked
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_central_first_checked
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_central_second_checked
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.identity_residue_first_Z_entry_00_00

/- Membership from fifteen generators -/
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.occupation_first_X_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.occupation_first_Z_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.occupation_second_X_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.occupation_second_Z_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.residue_first_X_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.residue_first_Z_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.residue_second_X_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.residue_second_Z_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.central_first_mem
#print axioms RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate.central_second_mem

/- The full complex block algebra -/
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.signedProduct_eq
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.blockUnit_mem_of_bits
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.blockUnit_mem_of_generators
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.blockUnit_expansion
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.bitMatrix_adjoin_eq_top
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.generator_adjoin_eq_top
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.generator_mem_iff_all
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.unitBasis_apply
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.complexBlocks_finrank

/- Do the specified products form a basis? -/
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.basis_raw
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.packed_raw
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.table_eq
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.table_sized
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.covers_of_valid
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.product_rep
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate.all_rows
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.product_span_eq_top
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.product_linearIndependent
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.productBasis_apply
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.product_expansion
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.product_expansion_unique

/- Does the choice of length reading affect a mass fit? -/
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.converted_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.threshold_mass_unique
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.threshold_mass_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.threshold_family_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.fine_mass_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.integer_mass_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.ratio_candidates
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.integer_electron_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.distinct_fits
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.integer_band_iff
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.fine_excluded
#print axioms RecognitionPhysics.Derivation.Constants.RecognitionLength.assigned_excluded

/- What do signed and unsigned mixing data identify? -/
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.related_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.sample_iff_related
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.singular_fiber
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.edge_match
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.edge_possible
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.edge_phases
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.edge_projections
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_quartet
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_observe_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.realizing_ortho
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.realizing_entries
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_representative
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_image_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.full_unsigned
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.conjugate_iff
#print axioms RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing.real_class_iff

/- How do the two observed losses bound the generator? -/
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.local_bound
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.two_samples
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.short_time
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.observation
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.penalty_eq
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.finite_bound
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.uniform_bound
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.three_measurements
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.quadratic
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.ambiguity
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.no_linear_bound
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.two_entries
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.upper
#print axioms RecognitionPhysics.Derivation.Quantum.GeneratorRate.unit_ball

/- How much can a readable error label tell a receiver? -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.channel
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.decoded
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.recovery
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.ceiling_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.signal_eq
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.polygon_low
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.polygon_middle
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.polygon_high
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mass.model_error
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mass.model_q
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.family_upper
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.family_exact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.family_full_exact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.polygon_lower
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.polygon_full_lower
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.improved
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.improved_restricted
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.comparison
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.half_deficit
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged.Mixture.floor

/- How many full comparison laws suffice? -/
#print axioms RecognitionPhysics.Derivation.Foundation.TwoShifts.zero
#print axioms RecognitionPhysics.Derivation.Foundation.TwoShifts.all_steps
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.Midpoints.linear
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.midpoint_formula
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.two_rows_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.unit_step
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.fixed_steps_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.curvature_bound
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.perUnit_limit
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.cofinal_canonical
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.one_center
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.one_row_iff
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.scaled_bound
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.positive_step
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.scaled_row
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.diagonal_lower
#print axioms RecognitionPhysics.Derivation.Foundation.AttainedCosts.sharp_diagonal_iff

/- What fixes the inverse coupling curve? -/
#print axioms RecognitionPhysics.Derivation.Constants.AlphaExponentialForm.gap_curve_unique
#print axioms RecognitionPhysics.Derivation.Constants.AlphaExponentialForm.exponential_form_proved
#print axioms RecognitionPhysics.Derivation.Constants.AlphaExponentialForm.gap_value_unique

/- Which effects identify a specified evolution? -/
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.access_score
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.branch_iff
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.unitary_iff
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.anchored_iff
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.sample_iff
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.sample_offset
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.sample_references
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.two_samples
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.optimized_obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.predicted_obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.fixed_criterion
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.balanced_errors
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.score_loss
#print axioms RecognitionPhysics.Derivation.Quantum.AvailableEffects.generator_loss

/- What is the optimal recovery error for damping? -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.root
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.Cubic.unique
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.Cubic.strict
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.reverse_recovers
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.response_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.floor
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.exact_error
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.all_effects
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.restricted
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.sharper
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.crossing_exists
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.above_edge
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping.obstruction

/- What does calibration leave undetermined? -/
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.unique_coefficient
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.composition_iff
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.ledger_coefficient
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.ratio_laws
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.one_diagonal
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.canonical_iff_composition
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.laws_iff_affine
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.diagonal_iff
#print axioms RecognitionPhysics.Derivation.Foundation.LogicComposition.calibrated_counterexample

/- When is balance isolated? -/
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.threshold_attained
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.threshold_iff
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.threshold_inverse
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.isolated_iff_gap
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.stable_member_iff
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.no_gap_iff
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.finite_gap
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.finite_config
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.strict_without_gap
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.gap_with_interval

/- Which ratio families have a gap? -/
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.dense_steps_iff
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.least_of_not_dense
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.progression
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.least_cost
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.gap_iff
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.no_gap_iff_dense
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.power_relation
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.golden_succ_irrational
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.golden_power_irrational
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.rational_exclusion
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.golden_rational_dense
#print axioms RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily.orbit_cost_near_zero

/- How do bounds on later terms restrict the limit? -/
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.attainable_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.limited_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.magnitude_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.window_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.unbounded_completion
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.all_targets_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.geometric_sum
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.geometric_freedom_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.geometric_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.minimum_attained
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.zero_cap_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.first_values
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.reference_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.reference_window_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.geometric_reference_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.required_intervals
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.two_term_criterion

/- How do restricted and unrestricted scoring compare? -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.maxima_exist
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.signal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.restricted_signal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.full_signal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.transport
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.erase_report
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.flag_maxima
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.flag_signal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.attainable_iff
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.recover_above
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.budget_iff
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection.optimum_eq

/- Hodge maps and energy at individual sites -/
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.empty_example
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.energy_formula
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.middle
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.middle_identity
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.middle_rigidity
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.negative_square_impossible
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.pointwise_diagonal
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.pointwise_square
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.scalarHodge
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.signature_iff
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.unit_example

/- Energy summed over a finite set -/
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.energy
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.sizeSq
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.sizeSq_zero
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.on_line
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.zero_square
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.positive_square
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.nonnegative_iff
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.mapped
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.negative_iff
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.turn
#print axioms RecognitionPhysics.Physics.Electromagnetism.MaxwellDEC.TotalEnergy.turn_example

/- One correction series for two targets -/
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.Shared
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.bounded_shared_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.commonRadius
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.divergent_shared_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.least_common_radius
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.shared_iff
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.shared_interval
#print axioms RecognitionPhysics.Derivation.Constants.CorrectionEnvelope.shared_radius_iff

/- Attainable gains and repeated exchange -/
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.Exchange
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.Pair
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.attainment
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.bound_all
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.calibrated_interval
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.column_det
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.column_form
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.column_sum
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.completed_square
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.crossTerm
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.endpoints_iff
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.exact_interval
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.gain_iff
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.gains
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.left
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.necessity
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.of_nonzero
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.orbit_comparison
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.price
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.radius
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.radius_sq
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.reciprocal_iff
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.report_at_maximum
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.reversible_interval
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.right
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.same_interval
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.scale_size
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.shear
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.shear_price
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.shear_reporting
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.shear_shortfall
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.shear_twice
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.sizeSq
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.stretch
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.stretch_orbit
#print axioms RecognitionPhysics.Derivation.Exchange.GainInterval.stretch_price

/- Conserving changes on connected bonds -/
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.shift
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.balanced
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.total
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.conserved
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.reading
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.jump
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.reflected
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.jump_as_response
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.increasing
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.reading_eq
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.Crosses
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.Agrees
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.edge_order
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.no_increase
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.recover

/- What an uncrossed cut permits -/
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.assign
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.flow_assign
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.total_assign
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.same_cost
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.same_incident_cost
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.inverted
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.differs
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.missing_total
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.splitFlow
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.sum_split
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.missing_cut
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.Identifies
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.identifies_iff

/- Separation in one comparison -/
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.centered
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.increment
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.increment_le
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.midpoint
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.discrepancy
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.separation
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.straddling

/- Sharp uncertainty in relative log flows -/
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.Within
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.separated
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.relative_bound
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.examplePair
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.pair_total
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.pair_diff
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.exact_reading
#print axioms RecognitionPhysics.Derivation.Foundation.ConservingReadings.possible_iff

/- Recovery near zero qubit signal -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.strength
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.rotate
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment_one
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment_unital
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.maximize
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment_optimal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.pair
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.moment_pair
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.mass
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.pair_square
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.pair_unit
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.aligned_moment
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.alignment
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.leak
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.split_term
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.split_channel
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.adjusted_recovery
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.shift
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.both
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.shift_hermitian
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.both_hermitian
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.shift_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.both_square
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.both_sum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.chart
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.positive_chart
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.Blocks
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.piece
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.pieces
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.rows_entry
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.rows_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.target
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.rows_report
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.mean_exists
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.decoder_exists
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.alternate
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.strength_one
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.strength_report
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.z_value
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.x_value
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.alt_value
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.score_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.target_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.decoder_strength
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.tangent
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.recovery
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.uniform
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.sharper
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.binary_gap
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.upper_optimum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.near_zero
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.restricted_interval
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.full_interval
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.sharp_full_slope
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal.sharp_slope

/- Fixed laws and time windows -/
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.ramp_integral
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.triangle_integral
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.coefficient_eq
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.response
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.rate_eq
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.response_nonneg
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.sinc_bound
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.fixed_time
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.sinc_decay
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.atom_limit
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.spectral_nonneg
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.no_atom
#print axioms RecognitionPhysics.Thermodynamics.ChargeSpectrum.joint_rate

/- Concentration near one frequency -/
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.blend
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.blend_integral
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.blend_charFun
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.blend_weak
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.window
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.window_pos
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.window_limit
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.weight
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.weight_limit
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.narrow
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated_weak
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated_integrable
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.response_zero
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.response_blend
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.response_narrow
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated_rate
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.shifted_limit
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.no_common_bound
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated_charFun_bound
#print axioms RecognitionPhysics.Thermodynamics.ChargeConcentration.concentrated_tight

/- What spectral limits leave open -/
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_norm
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_integrable
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_first_moment
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_exp_integrable
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_moment
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.normal_counterexample
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rareWeight
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_weak
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_bound
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_joint_rate
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_exp_integrable
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.moment
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_moment
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.rare_growth
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.weak_growth_nonneg
#print axioms RecognitionPhysics.Thermodynamics.ChargeMomentSeparation.attainable_growth_iff

/- Paths of metrics -/
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.Family
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.density
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw_zero
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw_outside
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw_nondeg
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.inv_smooth_at
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw_smooth_at
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.density_smooth_at
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.slice
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.entry_smooth
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.velocity
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.inv_deriv
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.raw_deriv
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.density_deriv
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.volumeChange
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.volume_deriv
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.line
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.variation_eq
#print axioms RecognitionPhysics.Physics.Gravity.MetricPaths.velocity_line

/- Equality through first order -/
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.Contact
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.slice_deriv
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_const
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_mul
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_add
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_sub
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_sum
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_partial
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.Tangent
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_raw
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_inverse
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_density
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_christoffel
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_riemann
#print axioms RecognitionPhysics.Physics.Gravity.MetricContact.same_eh

/- Action along a metric path -/
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.action
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.partial_local
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.density_local
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.outside
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.action_integral
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.tangent_action
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.action_velocity
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.first_variation
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.all_paths
#print axioms RecognitionPhysics.Physics.Gravity.PathAction.all_paths_iff

/- Prescribing volume -/
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.scale_density
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target_zero
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target_fixed
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target_smooth
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target_deriv
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.target_positive
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.factor
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.line_positive
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.factor_zero
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.factor_fixed
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.factor_deriv
#print axioms RecognitionPhysics.Physics.Gravity.AffineVolume.realize

/- The two exact volume constraints -/
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.Pointwise
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.Integrated
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.integrable_differences
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.implication
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.trace_zero
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.integrated_zero
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.pointwise_tangent
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.integrated_tangent
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.Critical
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.pointwise_iff
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.integrated_iff
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.exact_iff
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.strict_example
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.different_constraints
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.proportional
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.transverse
#print axioms RecognitionPhysics.Physics.Gravity.ExactVolume.read_constant

/- Mass coordinates -/
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.unitScale
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.unit_pos
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.clock
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.shape
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.clock_pos
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.shape_pos
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.action_eq
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.gravity_eq
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.origin_eq
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.unique_coordinates
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassCoordinates.unique_mass_tick

/- Matching feasible mass ranges -/
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.Anchors
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.clockLow
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.clockHigh
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.clock_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.fiber_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.low
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.high
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.low_pos
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.order_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.shape_iff
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.lower
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.upper
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.lower_pos
#print axioms RecognitionPhysics.Derivation.Constants.AnchorMassRange.projection

/- Candidate scales -/
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.Hit
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.AtScale
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.proton_pos
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.calibrated
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.first
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.first_le
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.rise
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.rise_ge
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.rise_min
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.hit_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.large_hit
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.large
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.shift
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.first_boundary
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.boundary
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.tighten
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.Check
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.check_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.Four
#print axioms RecognitionPhysics.Derivation.Constants.MassScaleCandidates.four_iff

/- Joint calibration -/
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.Joint
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.scale_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.joint_iff
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.recover
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.massLow
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.massHigh
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.single_band
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.fixed_scale
#print axioms RecognitionPhysics.Derivation.Constants.JointMassTest.fixed_iff

/- The tradeoff with time -/
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.reciprocal
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.cost
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.cost_order
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.cost_inv
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.mass_cost
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.effective
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.same_origin
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.fixed_reduction
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.reduction
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.optimum_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassClockFrontier.floor_iff

/- A clock and three masses -/
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.massTargets
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.matchedTick
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.requiredTick
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.matched_pos
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.unit_anchors
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.forced
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.at_optimum
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.optimum_tick_iff
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.required_lt
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.change_tick
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.pairwise
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.threshold_tick_bounds
#print axioms RecognitionPhysics.Derivation.Constants.MassClockConflict.floor_tick

/- Two Planck conventions -/
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.root
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.root_pos
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.root_sq
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.root_lt_one
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_time
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_length
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_mass
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_time_pos
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_mass_pos
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.matching_length
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.nativeTriple
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.reconstructed
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.native_iff
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.converted
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.scale_mul
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.convert_iff
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.free_units_iff
#print axioms RecognitionPhysics.Derivation.Constants.PlanckUnitAudit.no_unit_change

/- Ratios under calibration -/
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.lengthRatio
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.timeRatio
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.massRatio
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.time_pos
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.mass_pos
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.external_iff
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.normalized
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.same_ratio
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.anchors
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.product
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.equal_anchors
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.identify
#print axioms RecognitionPhysics.Derivation.Constants.PlanckReadouts.readings_iff

/- The optimal common tolerance -/
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.root_bounds
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.factor_bounds
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.exact_anchors
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.exact_triple
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.triple_exists
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.anchors_exist
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.incompatible
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.discrepancy
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.leastError
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.least_bounds
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.at_balance
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.clock
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.time_limit
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.bound
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.equality
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.unique_optimum
#print axioms RecognitionPhysics.Derivation.Constants.PlanckConflict.tolerance_iff

/- Coherence from sharp readings -/
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.Normalized
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.corner_coefficients
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.select
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.Realizes
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.realizes_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.complete
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.branch_isometry
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.Frame
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.factor
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.embed
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.frame_isometry
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.overlap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reverse_overlap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.normalized_norm
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.overlap_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.polar
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.report_formula
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reduced
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.Form
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.embed_report
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.form_of_factor
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.classify
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.rates
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.isometry_left
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reflect
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reflect_tp
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reflected
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.decode
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.reflected_reference
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.achievable
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.extendOne
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.report_one
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.event_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.gap
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.lower
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.inhabited
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.least_error
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.coherence_unique
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.recovery_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.selective_recovery
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.interpolation_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.corner_of_coefficients
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.realize
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.sample
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.disk
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.same_frame
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.range
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.branchSum
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.sum_report
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.discarded
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.trivial_case
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.coordinate
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.coordinate_mul
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.coordinate_complete
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.coordinate_frame
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.successes
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.sector_contrast
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.success
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.one_decision
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.branch_read
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.calibration_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.readings
#print axioms RecognitionPhysics.Derivation.Quantum.SharpCoherence.from_readings

/- Several matrices per measurement outcome -/
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.spectral_section
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.supported
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.rearrange
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.stack
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Matches
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.stack_eq
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.postprocess
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.after
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.after_report
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.after_gram
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.after_sum
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.after_tp
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Branches
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.SectorGram
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.branches_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.branches_tp
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.corner_gram
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.branches_gram
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Pair
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.pair_exists
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Pair.orthogonal
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Pair.pure
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Pair.forms
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.transport
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.dilate
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.coeff
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.coeff_gram
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.coeff_normalized
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.mix
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.mix_product
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.mix_matches
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.cross
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.diagonal
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.cross_re
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.sign_contrast
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.cross_one
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.score
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Decodes
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.fin_decoder
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.mix_form
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.extract
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Decodes.accuracy
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.Decodes.split
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.pull
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.pull_probability
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.pull_effect
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.score_floor
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.best_score
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.optimal
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.gram_iff
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.any_pair
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.one_pair
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.score_bound
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.square
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.two_copies
#print axioms RecognitionPhysics.Derivation.Quantum.SectorRecovery.unrestricted

/- Real dimension and the cost of continuous evolution -/
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.unit_rescale
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.perpendicular
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.even_count
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.radial
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.square
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.squared
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.length
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.line_counterexample
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.square_iff
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.complex_square
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.complex_only_insufficient
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.reading
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.read
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.original
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.extra
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.separate
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.count
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.count_ball
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.extend
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.read_law
#print axioms RecognitionPhysics.Derivation.Quantum.PassThreshold.sharp_weight
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.mode
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.diagonal_iff
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.permutation_action
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.return_time
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.fixing
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.two_times_fix
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.generator_diagonal
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.constant_magnitudes
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.admissible
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.two_times_iff
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.sector_invariant
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.tick
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.same_magnitudes
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.tick_boundary
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.mean
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.mean_square
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.turn_at
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.rational_exception
#print axioms RecognitionPhysics.Derivation.Quantum.ModeFlow.phase_example

/- What the first shell contributes -/
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.required
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.beyond
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.forward
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.unit_exit
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.neighbor_ratio
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.beyond_eq
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.outward_positive
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.loop_from_returns
#print axioms RecognitionPhysics.Derivation.Constants.ExitBalance.required_decreases

/- The radius two ball -/
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.Point
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.Site
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.origin
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.sites
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.directions
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.directions_six
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.adjacent
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.shell
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.mem
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.symmetric
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.inner_six
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.shell_one
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.origin_away
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.shell_five
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.no_triangle
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.links
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.native
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.total
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.profile
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.on_first
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.at_center
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.at_neighbor
#print axioms RecognitionPhysics.Derivation.Constants.NativeSphere.realizing

/- Testing the central weights -/
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.AtRate
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.necessary
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.sufficient
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.attainable_iff
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.fit_load
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.first_shell_test
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.fit_available
#print axioms RecognitionPhysics.Derivation.Constants.ExitCalibration.fit_and_miss

/- Luminosity profiles -/
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.logValue
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.density
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.density_formula
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.reference
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.sample
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.sample_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.bend
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.det
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.det_pos
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.bend_sample
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.slope
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.two_points
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.fit_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.inferParams
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.inverse_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.finite_cutoff_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile.power_iff

/- Uncertainty about the cutoff -/
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.within
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.valid
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.width
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.width_nonneg
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.bend_bound
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.tilt
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.tilt_bend
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.tilt_within
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.multiplier
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.range_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.possible_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds.equal_width

/- Allowing a comparison cost -/
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.score
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.matched
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.nonneg
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.symmetric
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.strict
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.golden
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.radius
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.radius_nonneg
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.radius_exact
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.score_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.radii
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.valid_radii
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.passes
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.passes_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.fixed_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.positive_iff
#print axioms RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison.common_iff

/- Counting decoupled particles -/
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.number_integrable
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.fermi_number
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.population
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.population_eq
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.conservation_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.numberRatio
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.energyRatio
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.number_eq
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.energy_eq_ratio
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.entropy_iff_number
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.relation
#print axioms RecognitionPhysics.Derivation.Cosmology.FermionNumbers.energy_of_entropy

/- Reading the populations -/
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.realizes
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.temperature
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.recover
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.witness
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.empty
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.realizes_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.cooling_injective
#print axioms RecognitionPhysics.Derivation.Cosmology.BathReadings.positive_identifies

/- Separating the energy ratios -/
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.compatible
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.target_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.value
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.value_pos
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.value_cube
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.energy_at
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.attained
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.spectrum
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.decreasing
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.next_fraction
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.first_iff
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.gap
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.gap_pos
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.boundary
#print axioms RecognitionPhysics.Derivation.Cosmology.EnergySeparation.tolerance_iff

/- Zero modes and reciprocals -/
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.form
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.zeroMode
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.pole
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.dual
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.form_apply
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.form_symmetric
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.form_diag
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.form_mul
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.dual_twice
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.pole_orthogonal
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.dual_complement
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.pole_fixed_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianModes.pole_zero_iff

/- Removing the damping -/
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.mode_limit
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.scaled
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.expansion
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.finite_imaginary
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.residue
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.entry_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary.finite_iff

/- Recovering a scaled form -/
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.response
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.unique
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.exists_response
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.reverse_response
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.attainable
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.same_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.damping_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.zero_iff
#print axioms RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery.native_product

/- The least qubit recovery budget -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.Slots
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.Frame
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.mass
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.marginal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.cross
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.feasible
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.body
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.pairRows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.part
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.size
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.mass_rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.marginal_rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.cross_rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.rows_feasible
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.part_mem
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.realize
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.discard
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.discard_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.zero_mem
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.body_convex
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.factor_entry
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.factor_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.body_compact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.evaluate
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.small_parameter
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.distance_expansion
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.separate
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.leakage
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.deviation
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.split
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.scaled_split
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.recover_part
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.recover_body
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.coiso
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.post
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.post_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.post_mem
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.polar_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.density_separates
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.fidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.probe_fidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.probe_floor
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.trace_part
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.normalized
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.failure
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.Passes
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.Works
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.passes_of_works
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.body_of_passes
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.minimax
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.gram_iff
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.works_mono
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.test_iff
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.closed_works
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.cost
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.works_nonneg
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.least_cost
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.density_compact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.closed_all
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.Obstruction
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.obstruction_closed
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.saddle
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.admissible
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.signal_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.costs
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.budget_costs
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.optimum_least
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.optimum_lub
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.optimum_iff
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.GramBound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.budget_gram
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.sharp_gram
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.witness_below
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax.exact_reduction

/- The second coefficient for a weak signal -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.pull
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.pull_dual
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.pull_sub
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.pull_pos
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.branch
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.branch_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.branch_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.branch_value
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.two_branches
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.line
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.line_pos
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.top_state
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.Limited
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.slack
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.trace_pos
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.line_det
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.state_square
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.SpectrumData
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.spectrum_data
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.slack_det
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.trace_real
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.mixed_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.negative_product
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.compress
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.combination
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.Axis
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_hermitian
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_trace
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_det
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_scalar
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_compress
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.tilt_pair
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.transport
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.axis_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.signed_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.components
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.directions
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.bias
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.bias_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.joint
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.constraint
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.polynomial
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.quadratic_cost
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.quadratic_binary
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.quadratic_bounds
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.second
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.remainder
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.full_remainder
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.coefficient
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.full_coefficient
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature.restricted_coefficient

/- A bound from the two shells -/
#print axioms RecognitionPhysics.Derivation.Constants.EdgeLoad.cutoff

/- Distances and normalized loads -/
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.level
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.near
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.level_pos
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.at_origin
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.two_steps
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.return_subset
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.smaller
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.residual
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.ratio
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.center
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.sum_beyond
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.large
#print axioms RecognitionPhysics.Derivation.Constants.NeighborLoad.small

/- A necessary loss of weight -/
#print axioms RecognitionPhysics.Derivation.Constants.RadialWeight.FirstBound
#print axioms RecognitionPhysics.Derivation.Constants.RadialWeight.Geometric
#print axioms RecognitionPhysics.Derivation.Constants.RadialWeight.low_second
#print axioms RecognitionPhysics.Derivation.Constants.RadialWeight.fails_if_floor
#print axioms RecognitionPhysics.Derivation.Constants.RadialWeight.geometric_misses

/- Testing a geometric law -/
#print axioms RecognitionPhysics.Derivation.Constants.RadialSolution.weights
#print axioms RecognitionPhysics.Derivation.Constants.RadialSolution.center
#print axioms RecognitionPhysics.Derivation.Constants.RadialSolution.geometric
#print axioms RecognitionPhysics.Derivation.Constants.RadialSolution.solution

/- Six branches determine the recovery threshold -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.spectral_rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.swap
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.swap_effect
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.rows
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.rows_mass
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.rows_swap
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.pair_frame
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.reflect_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.score_eq
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sharp_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.output_nonempty
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.transport_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.split_channel
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Four
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.budget
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.compress
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram.budget_eq
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram.report_eq
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram.size_eq
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram.channel
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.sameGram.decoder
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.tp_compact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.best_block
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Moments
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.dependence
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.six_moments
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Block
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.moment
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.scale
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.scale_budget
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.scale_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.scale_fidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.scale_moment
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.recover_budget
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Label
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Branches
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Readout
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.feasible
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.budget_split
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.conditional_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.conditional_fidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.make_test
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test_of_channel
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.Output
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.embed
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.embed_pair
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.embed_total
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.embed_same
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.total
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct_tp
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.total_effect
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.total_embed
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct_score
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct_restrict
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct_fidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.realize
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.blocks_compact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.readout_compact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.totalScore
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.totalFidelity
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.continuous_scores
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.continuous_fidelities
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test_closed
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test_down
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test_iff_optimum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.test_iff_full

/- Attaining the exact signal in twelve coordinates -/
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.bounded
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.boundedSum
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.split_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.individual_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.make_saturated
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.reduce_saturated
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.direct_bound
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.reduce_exact
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.match_signal
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.exact_twelve
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.ExactCurve
#print axioms RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange.exact_curve_iff

/- Coordinates for four matrix blocks -/
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.E
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.entry
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.left_entry
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.right_entry
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.product
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.diagonal
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.row
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.corner
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.Fiber
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.Charts
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.analyze
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.synthesize
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.synthesize_analyze
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.analyze_synthesize
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.decomposition
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates.action_in_coordinates

/- The smallest faithful representation -/
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.nonzero_corner
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.faithful_iff
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.rank_formula
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.sharp_bound
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.Columns
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.onColumns
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.standard
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.sharp_example
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity.larger_example

/- Maps intertwining all fifteen generators -/
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.intertwining
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.Preserves
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.generators_iff
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.Maps
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.ActsBy
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.fiber_unique
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.preserves_of_fibers
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.classification
#print axioms RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries.realize

/- Separate weights on each side of a boundary -/
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.ensemble
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.selected
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.slice
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.total_mass
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.slice_mass
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.marginals
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.rectangle
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.of_factors
#print axioms RecognitionPhysics.Derivation.Information.BoundaryFactors.null_fiber

/- Additive local energies -/
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.side
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.side_sum_pos
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.energyMeasure
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.partition
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.split
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.total
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.admissible
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.law
#print axioms RecognitionPhysics.Derivation.Information.BoundaryEnergy.law_conditional

/- What a boundary must reveal -/
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.constantOn
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.rigid
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.pair_test
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.of_rigid
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.pairLaw
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.obstruction
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.universal_iff
#print axioms RecognitionPhysics.Derivation.Information.BoundaryInformation.hidden_bit
