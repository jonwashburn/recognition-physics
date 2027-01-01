import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology Matrix

noncomputable section

def fsF (ω x : ℝ) : ℝ := x * Real.log (1 + ω ^ 2 / x ^ 2) + 2 * ω * Real.arctan (x / ω)

theorem fs_deriv (ω x : ℝ) (hω : 0 < ω) (hx : 0 < x) : HasDerivAt (fsF ω) (Real.log (1 + ω ^ 2 / x ^ 2)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hp : 0 < 1 + ω ^ 2 / x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + ω ^ 2 * (y ^ 2)⁻¹) (ω ^ 2 * (-(↑2 * x ^ (2 - 1) * 1) / (x ^ 2) ^ 2)) x :=
    ((((hasDerivAt_id' x).pow 2).inv (pow_ne_zero 2 hx0)).const_mul (ω ^ 2)).const_add 1
  have hlog := h1.log (by positivity)
  have hprod := (hasDerivAt_id' x).mul hlog
  have harc := ((hasDerivAt_id' x).div_const ω).arctan
  have h := hprod.add (harc.const_mul (2 * ω))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))
  · have e : 1 + ω ^ 2 * (x ^ 2)⁻¹ = 1 + ω ^ 2 / x ^ 2 := by rw [div_eq_mul_inv]
    rw [e]
    field_simp
    ring
  · simp only [fsF, div_eq_mul_inv, Pi.add_apply, Pi.mul_apply]

theorem fs_cont0 (ω : ℝ) : ContinuousWithinAt (fsF ω) (Ici 0) 0 := by
  have hG : Continuous (fun x : ℝ => x * Real.log (x ^ 2 + ω ^ 2) - 2 * (x * Real.log x) + 2 * ω * Real.arctan (x / ω)) := by
    have h1 : Continuous (fun x : ℝ => x * Real.log (x ^ 2 + ω ^ 2)) := by
      by_cases hω : ω = 0
      · subst hω
        have : (fun x : ℝ => x * Real.log (x ^ 2 + 0 ^ 2)) = fun x => 2 * (x * Real.log x) := by
          funext x
          rw [show (0 : ℝ) ^ 2 = 0 by ring, add_zero, Real.log_pow]
          push_cast
          ring
        rw [this]
        exact continuous_const.mul Real.continuous_mul_log
      · exact continuous_id.mul ((continuous_pow 2 |>.add continuous_const).log (fun x => by positivity))
    exact (h1.sub (continuous_const.mul Real.continuous_mul_log)).add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const ω)))
  refine (hG.continuousWithinAt).congr (fun x hx => ?_) ?_
  · rcases (mem_Ici.1 hx).eq_or_lt with h | h
    · subst h
      simp [fsF]
    · unfold fsF
      have hx0 : x ≠ 0 := h.ne'
      rw [show 1 + ω ^ 2 / x ^ 2 = (x ^ 2 + ω ^ 2) / x ^ 2 by field_simp, Real.log_div (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      ring
  · simp [fsF]

theorem fs_lim (ω : ℝ) (hω : 0 < ω) : Tendsto (fsF ω) atTop (𝓝 (Real.pi * ω)) := by
  have hA : Tendsto (fun x : ℝ => x * Real.log (1 + ω ^ 2 / x ^ 2)) atTop (𝓝 0) := by
    have hup : Tendsto (fun x : ℝ => ω ^ 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact mul_nonneg hx.le (Real.log_nonneg (by have : 0 ≤ ω ^ 2 / x ^ 2 := by positivity
                                                  linarith))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + ω ^ 2 / x ^ 2 by positivity)
      have : x * Real.log (1 + ω ^ 2 / x ^ 2) ≤ x * (1 + ω ^ 2 / x ^ 2 - 1) := mul_le_mul_of_nonneg_left hl hx.le
      have e : x * (1 + ω ^ 2 / x ^ 2 - 1) = ω ^ 2 / x := by field_simp; ring
      linarith
  have hB : Tendsto (fun x : ℝ => Real.arctan (x / ω)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hω)
  have h := hA.add (hB.const_mul (2 * ω))
  rw [show (0 : ℝ) + 2 * ω * (Real.pi / 2) = Real.pi * ω by ring] at h
  exact h

theorem mode_frequency_integral (ω : ℝ) (hω : 0 < ω) : ∫ ξ in Ioi (0 : ℝ), Real.log (1 + ω ^ 2 / ξ ^ 2) = Real.pi * ω := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (fs_cont0 ω) (fun x hx => fs_deriv ω x hω hx)
    (fun x _ => Real.log_nonneg (by have : 0 ≤ ω ^ 2 / x ^ 2 := by positivity
                                    linarith)) (fs_lim ω hω)
  rw [h]
  simp [fsF]

theorem mode_integrable (ω : ℝ) (hω : 0 < ω) : IntegrableOn (fun ξ : ℝ => Real.log (1 + ω ^ 2 / ξ ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (fs_cont0 ω) (fun x hx => fs_deriv ω x hω hx)
    (fun x _ => Real.log_nonneg (by have : 0 ≤ ω ^ 2 / x ^ 2 := by positivity
                                    linarith)) (fs_lim ω hω)

theorem modes_frequency_integral {n : ℕ} (ω : Fin n → ℝ) (hω : ∀ i, 0 < ω i) :
    ∫ ξ in Ioi (0 : ℝ), ∑ i, Real.log (1 + ω i ^ 2 / ξ ^ 2) = Real.pi * ∑ i, ω i := by
  rw [integral_finset_sum _ (fun i _ => mode_integrable (ω i) (hω i)), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mode_frequency_integral (ω i) (hω i))

theorem plates_det_ratio {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    det (A + V) = det A * det (1 + A⁻¹ * V) := by
  rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left A V hA]

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
