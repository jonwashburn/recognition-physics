import RecognitionPhysics.Derivation.Constants.SeamDepthOptima

namespace RecognitionPhysics.Derivation.Constants.SeamGeometryComparisons

open AlphaGenesis AlphaGenesis.SeamGrammar AlphaGenesis.SeedSeam
open SeamWeightIntervals SeamDepthOptima ExternalAnchors

theorem walk_interval :
    137.0363802906 < correctedAlphaInv deltaWalk ∧
    correctedAlphaInv deltaWalk < 137.0363802909 := by
  rw [deltaWalk_eq]
  change 137.0363802906 < value 6 ∧ value 6 < 137.0363802909
  obtain ⟨hl, hu⟩ := estimate (w := 6) (by norm_num) (by norm_num)
  exact ⟨lt_trans (by norm_num [below]) hl, hu.trans (by norm_num [above])⟩

theorem face_interval :
    137.0363405597 < correctedAlphaInv deltaFace ∧
    correctedAlphaInv deltaFace < 137.0363405600 := by
  rw [deltaFace_eq]
  change 137.0363405597 < value (5 + phi) ∧ value (5 + phi) < 137.0363405600
  obtain ⟨hl, hu⟩ := PhiLadder.phi_bracket_tight
  have h1 := (estimate (w := 6.618033989) (by norm_num) (by norm_num)).1.trans
    (value_decreasing (show 5 + phi < 6.618033989 by linarith))
  have h2 := (value_decreasing (show 6.618033988 < 5 + phi by linarith)).trans
    (estimate (w := 6.618033988) (by norm_num) (by norm_num)).2
  exact ⟨lt_trans (by norm_num [below]) h1, h2.trans (by norm_num [above])⟩

theorem stated_geometry_errors :
    (18148.26 < error (emittedWeight walkDepth) ∧
      error (emittedWeight walkDepth) < 18148.29) ∧
    (16256.31 < error (emittedWeight faceDepth) ∧
      error (emittedWeight faceDepth) < 16256.34) := by
  obtain ⟨hw, hx⟩ := walk_interval
  obtain ⟨hf, hg⟩ := face_interval
  have hm : alpha_inv_CODATA < correctedAlphaInv deltaWalk := by
    unfold alpha_inv_CODATA; linarith
  have hn : alpha_inv_CODATA < correctedAlphaInv deltaFace := by
    unfold alpha_inv_CODATA; linarith
  rw [emittedWeight_walk, emittedWeight_face, error, error, value, value, ← deltaWalk_eq,
    ← deltaFace_eq, abs_of_pos (sub_pos.mpr hm), abs_of_pos (sub_pos.mpr hn),
    lt_div_iff₀ width_pos, div_lt_iff₀ width_pos, lt_div_iff₀ width_pos, div_lt_iff₀ width_pos]
  unfold alpha_inv_CODATA alpha_inv_CODATA_uncertainty
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem needed_shift {step : Edge → Edge → Prop} {d : Edge → ℕ} (hd : IsSeedDepth step d)
    {δ : ℝ} (h : within3Sigma
      (correctedAlphaInv (seedSeamFunctional d spectralLoad) + δ)
      alpha_inv_CODATA alpha_inv_CODATA_uncertainty) :
    δ < -12640 * alpha_inv_CODATA_uncertainty := by
  have hs : 12643.01 < error (emittedWeight d) :=
    seed_error.1.trans_le (seed_minimum.2 ⟨step, d, hd, rfl⟩)
  have hx : emittedWeight d ≤ 35 / 3 :=
    (direct_weight_bound hd).trans (by linarith [direct_weight_interval.2])
  rw [error, abs_of_pos (sub_pos.mpr (below_twelve hx)), lt_div_iff₀ width_pos] at hs
  rw [seedSeamFunctional_eq] at h
  change within3Sigma (value (emittedWeight d) + δ) alpha_inv_CODATA
    alpha_inv_CODATA_uncertainty at h
  rw [within3Sigma, withinSigma, abs_le] at h
  linarith [width_pos]

end RecognitionPhysics.Derivation.Constants.SeamGeometryComparisons
