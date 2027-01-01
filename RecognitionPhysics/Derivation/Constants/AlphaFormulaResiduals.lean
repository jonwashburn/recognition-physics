import RecognitionPhysics.Derivation.Constants.AlphaInputIntervals
import RecognitionPhysics.Derivation.Constants.AlphaDerivation
import RecognitionPhysics.Derivation.Constants.AlphaHigherOrder
import RecognitionPhysics.Derivation.Constants.ExternalAnchors

namespace RecognitionPhysics.Derivation.Constants.AlphaFormulaResiduals

open AlphaInputIntervals ExternalAnchors

noncomputable section

def firstOrder : ℝ :=
  AlphaHigherOrder.alpha_seed - AlphaHigherOrder.f_gap w8_from_eight_tick + AlphaHigherOrder.delta_1

theorem same_seed : AlphaHigherOrder.alpha_seed = alpha_seed := by
  simp only [AlphaHigherOrder.alpha_seed, AlphaHigherOrder.passive_edges_eq, alpha_seed,
    Nat.cast_ofNat]

theorem same_gap : AlphaHigherOrder.f_gap w8_from_eight_tick = f_gap := rfl

theorem same_curvature : AlphaHigherOrder.delta_1 = delta_kappa := by
  simp only [AlphaHigherOrder.delta_1, AlphaHigherOrder.delta_1_numerator,
    AlphaHigherOrder.delta_1_denominator_nat, AlphaHigherOrder.delta_1_power,
    Nat.cast_ofNat, delta_kappa]

theorem opposite_signs :
    AlphaDerivation.alphaInv_derived = alpha_seed - f_gap - delta_kappa ∧
    firstOrder = alpha_seed - f_gap + delta_kappa := by
  constructor
  · rw [AlphaDerivation.alphaInv_derived_eq_formula, alpha_seed, delta_kappa]
    ring
  · rw [firstOrder, same_seed, same_gap, same_curvature]

theorem signed_difference :
    AlphaDerivation.alphaInv_derived - firstOrder = -2 * delta_kappa := by
  rw [opposite_signs.1, opposite_signs.2]
  ring

theorem additive_intervals :
    (137.0348851719 < AlphaDerivation.alphaInv_derived ∧
      AlphaDerivation.alphaInv_derived < 137.0348851721) ∧
    (137.0282855708 < firstOrder ∧ firstOrder < 137.0282855711) := by
  rw [opposite_signs.1, opposite_signs.2]
  obtain ⟨hs, ht⟩ := seed_interval
  obtain ⟨hg, hh⟩ := gap_interval
  obtain ⟨hk, hj⟩ := curvature_interval
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem reference_shift :
    AlphaHigherOrder.CODATA_alpha_inv - alpha_inv_CODATA = 0.000000029 := by
  norm_num [AlphaHigherOrder.CODATA_alpha_inv, alpha_inv_CODATA]

theorem both_references_bracketed :
    firstOrder < AlphaDerivation.alphaInv_derived ∧
    AlphaDerivation.alphaInv_derived < alpha_inv_CODATA ∧
    alpha_inv_CODATA < AlphaHigherOrder.CODATA_alpha_inv ∧
    AlphaHigherOrder.CODATA_alpha_inv < alphaInv := by
  obtain ⟨⟨ha, hb⟩, _, hc⟩ := additive_intervals
  have he := exponential_interval.1
  unfold alpha_inv_CODATA AlphaHigherOrder.CODATA_alpha_inv
  exact ⟨by linarith, by linarith, by norm_num, by linarith⟩

theorem residual_identities :
    AlphaHigherOrder.additive_residual w8_from_eight_tick =
      AlphaHigherOrder.CODATA_alpha_inv - firstOrder ∧
    AlphaHigherOrder.exponential_residual w8_from_eight_tick =
      alphaInv - AlphaHigherOrder.CODATA_alpha_inv := by
  refine ⟨rfl, ?_⟩
  rw [AlphaHigherOrder.exponential_residual, same_seed, same_gap, alphaInv, neg_div]

theorem residuals_unconditional :
    0.0077136348 < AlphaHigherOrder.additive_residual w8_from_eight_tick ∧
    AlphaHigherOrder.additive_residual w8_from_eight_tick < 0.0077136353 ∧
    0.0007668010 < AlphaHigherOrder.exponential_residual w8_from_eight_tick ∧
    AlphaHigherOrder.exponential_residual w8_from_eight_tick < 0.0007668012 := by
  rw [residual_identities.1, residual_identities.2, AlphaHigherOrder.CODATA_alpha_inv]
  obtain ⟨ha,hb⟩ := additive_intervals.2
  obtain ⟨hc,hd⟩ := exponential_interval
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def inReferenceWidths (x : ℝ) := (x - alpha_inv_CODATA) / alpha_inv_CODATA_uncertainty

theorem signed_width_intervals :
    (36515 < inReferenceWidths alphaInv ∧ inReferenceWidths alphaInv < 36516) ∧
    (-53048 < inReferenceWidths AlphaDerivation.alphaInv_derived ∧
      inReferenceWidths AlphaDerivation.alphaInv_derived < -53047) ∧
    (-367315 < inReferenceWidths firstOrder ∧ inReferenceWidths firstOrder < -367314) := by
  obtain ⟨⟨ha,hb⟩, hc, hd⟩ := additive_intervals
  obtain ⟨he,hf⟩ := exponential_interval
  have hp : 0 < alpha_inv_CODATA_uncertainty := by norm_num [alpha_inv_CODATA_uncertainty]
  simp only [inReferenceWidths, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end

end RecognitionPhysics.Derivation.Constants.AlphaFormulaResiduals
