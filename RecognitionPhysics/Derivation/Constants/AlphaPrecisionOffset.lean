import RecognitionPhysics.Derivation.Constants.AlphaSeriesLimits

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1 CODATA_alpha_inv AlphaPrecisionHypothesis)
open AlphaInputIntervals ExternalAnchors

theorem separation_interval :
    1.2017911870198 < separation ∧ separation < 1.2017911870202 := by
  rw [separation,same_curvature]
  obtain ⟨a,b⟩ := gap_interval
  obtain ⟨c,d⟩ := curvature_interval
  constructor <;> linarith

theorem separation_pos : 0 < separation := by linarith only [separation_interval.1]

theorem prescribed_limit (p : AlphaPrecisionHypothesis) :
    Tendsto (spectral p.deltas) atTop (nhds (CODATA_alpha_inv - separation)) := by
  have h := spectral_limit (d := p.deltas) p.converges_to_CODATA
  rw [p.delta_1_matches] at h
  exact h

theorem prescribed_interval :
    135.8342080189798 < CODATA_alpha_inv - separation ∧
      CODATA_alpha_inv - separation < 135.8342080189802 := by
  obtain ⟨a,b⟩ := separation_interval
  unfold CODATA_alpha_inv
  constructor <;> linarith

theorem no_shared_limit {d : ℕ → ℝ} (hd : d 1 = delta_1) {x : ℝ}
    (hp : Tendsto (precision d) atTop (nhds x)) :
    ¬ Tendsto (spectral d) atTop (nhds x) := by
  rw [same_limit_iff hp, hd]
  exact ne_of_lt (lt_of_sub_pos separation_pos)

theorem prescribed_tail (p : AlphaPrecisionHypothesis) :
    Tendsto (later p.deltas) atTop (nhds (CODATA_alpha_inv - AlphaHigherOrder.alpha_seed)) :=
  (precision_iff p.deltas _).mp p.converges_to_CODATA

theorem additive_tail {d : ℕ → ℝ} (hd : d 1 = delta_1) :
    Tendsto (spectral d) atTop (nhds CODATA_alpha_inv) ↔
      Tendsto (later d) atTop
        (nhds (AlphaHigherOrder.additive_residual w8_from_eight_tick)) := by
  rw [residual_identities.1, spectral_iff hd]

theorem required_tail_intervals :
    (-1.1940775519510 < CODATA_alpha_inv - AlphaHigherOrder.alpha_seed ∧
      CODATA_alpha_inv - AlphaHigherOrder.alpha_seed < -1.1940775519508) ∧
    (0.0077136348 < CODATA_alpha_inv - firstOrder ∧
      CODATA_alpha_inv - firstOrder < 0.0077136353) := by
  obtain ⟨a,b⟩ := seed_interval
  obtain ⟨c,d,_⟩ := residuals_unconditional
  rw [residual_identities.1] at c d
  refine ⟨?_,c,d⟩
  rw [same_seed,CODATA_alpha_inv]
  constructor <;> linarith only [a,b]

/-- Reversing the curvature sign instead, as in the other public
first-order formula, still leaves a positive correction to the same target. -/
theorem opposite_sign_still_short :
    0.0011140339 < CODATA_alpha_inv - AlphaDerivation.alphaInv_derived ∧
      CODATA_alpha_inv - AlphaDerivation.alphaInv_derived < 0.0011140341 ∧
      AlphaHigherOrder.alpha_seed - AlphaDerivation.alphaInv_derived = f_gap + delta_1 := by
  obtain ⟨a,b⟩ := additive_intervals.1
  rw [CODATA_alpha_inv]
  refine ⟨by linarith only [b],by linarith only [a],?_⟩
  rw [opposite_signs.1, same_seed, same_curvature]
  ring

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
