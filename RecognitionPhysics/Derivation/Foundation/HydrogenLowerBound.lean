import RecognitionPhysics.Derivation.Foundation.HydrogenBoundAssembly

namespace RecognitionPhysics.Derivation.Foundation.HydrogenLowerBound

open MeasureTheory AtomicForms HydrogenFieldReg HydrogenLowerBoundEps HydrogenBoundAssembly
open Metric Filter Topology Set VariationalGround

noncomputable section

variable {φ : Space 3 → ℝ}

def invNormBall (R : ℝ) (x : Space 3) : ℝ := if ‖x‖ < R then 1 / ‖x‖ else 0

theorem invNormBall_integrable (R : ℝ) : Integrable (invNormBall R) := by
  have hfun : invNormBall R = fun x => (fun y : ℝ => if y < R then 1 / y else 0) ‖x‖ := rfl
  rw [hfun]
  apply (integrable_fun_norm_addHaar volume (f := fun y : ℝ => if y < R then 1 / y else 0)).mpr
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  have heq : EqOn (fun y : ℝ => y ^ (3 - 1) * (if y < R then 1 / y else 0))
      ((Iio R).indicator fun y => y) (Ioi 0) := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    by_cases hyR : y < R
    · simp only [hyR, if_true, indicator_of_mem (show y ∈ Iio R from hyR)]
      field_simp
    · simp only [hyR, if_false, mul_zero]
      rw [indicator_of_notMem (show y ∉ Iio R from hyR)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  have hI : IntegrableOn (fun y : ℝ => y) (Icc 0 R) := continuous_id.integrableOn_Icc
  have hsub : Ioi (0 : ℝ) ∩ Iio R ⊆ Icc 0 R := fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  show IntegrableOn ((Iio R).indicator fun y : ℝ => y) (Ioi 0)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have : (Ioi (0 : ℝ)).indicator ((Iio R).indicator fun y : ℝ => y) =
      (Ioi (0 : ℝ) ∩ Iio R).indicator fun y : ℝ => y := by
    rw [indicator_indicator]
  rw [this, integrable_indicator_iff (measurableSet_Ioi.inter measurableSet_Iio)]
  exact hI.mono_set hsub

theorem sq_div_norm_integrable (h : Admissible φ) : Integrable fun x => φ x ^ 2 / ‖x‖ := by
  obtain ⟨M, hM⟩ := admissible_bounded h
  obtain ⟨R, _, hR⟩ := support_in_ball h
  have hmeas : AEStronglyMeasurable (fun x => φ x ^ 2 / ‖x‖) volume :=
    ((h.1.choose_spec.continuous.pow 2).measurable.div measurable_norm).aestronglyMeasurable
  refine ((invNormBall_integrable R).const_mul (M ^ 2)).mono' hmeas (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _))]
  unfold invNormBall
  by_cases hx : ‖x‖ < R
  · simp only [hx, if_true]
    have hφ : φ x ^ 2 ≤ M ^ 2 := by
      have := hM x
      nlinarith [abs_nonneg (φ x), sq_abs (φ x)]
    calc φ x ^ 2 / ‖x‖ = φ x ^ 2 * (1 / ‖x‖) := by ring
      _ ≤ M ^ 2 * (1 / ‖x‖) := mul_le_mul_of_nonneg_right hφ (by positivity)
  · simp only [hx, if_false, mul_zero]
    have hxs : x ∉ tsupport φ := fun hmem => hx (by simpa using hR hmem)
    rw [image_eq_zero_of_notMem_tsupport hxs]
    simp

theorem sReg_tendsto (x : Space 3) :
    Tendsto (fun n : ℕ => sReg (1 / ((n : ℝ) + 1)) x) atTop (𝓝 ‖x‖) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => ‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (h0.pow 2)
  have h2 := h1.sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg x)] at h2
  exact h2

theorem sReg_ge_norm (ε : ℝ) (x : Space 3) : ‖x‖ ≤ sReg ε x := by
  have h := Real.sqrt_le_sqrt (show ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2 by nlinarith [sq_nonneg ε])
  rw [Real.sqrt_sq (norm_nonneg x)] at h
  exact h

theorem potential_tendsto (h : Admissible φ) :
    Tendsto (fun n : ℕ => ∫ x, φ x ^ 2 / sReg (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 (∫ x, φ x ^ 2 / ‖x‖)) := by
  have hne : ∀ᵐ x ∂(volume : Measure (Space 3)), x ≠ 0 := by
    have : volume ({0} : Set (Space 3)) = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.mp this
  apply tendsto_integral_of_dominated_convergence (fun x => φ x ^ 2 / ‖x‖)
  · intro n
    have hε : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    exact ((h.1.choose_spec.continuous.pow 2).div (sReg_cont hε)
      fun x => (sReg_pos hε x).ne').aestronglyMeasurable
  · exact sq_div_norm_integrable h
  · intro n
    filter_upwards [hne] with x hx
    have hε : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    have hs := sReg_pos hε x
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hs.le)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hxpos (sReg_ge_norm _ x)
  · filter_upwards [hne] with x hx
    have hxpos : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    exact tendsto_const_nhds.div (sReg_tendsto x) hxpos

theorem hydrogen_form_lower (h : Admissible φ) :
    -(1 / 2) * (∫ x, φ x ^ 2) ≤ (1 / 2) * (∫ x, kineticDensity φ x) - ∫ x, φ x ^ 2 / ‖x‖ := by
  have hlim : Tendsto (fun n : ℕ => (1 / 2) * (∫ x, kineticDensity φ x) -
      ∫ x, φ x ^ 2 / sReg (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 ((1 / 2) * (∫ x, kineticDensity φ x) - ∫ x, φ x ^ 2 / ‖x‖)) :=
    tendsto_const_nhds.sub (potential_tendsto h)
  apply ge_of_tendsto hlim
  filter_upwards with n
  exact hydrogen_bound_eps h (by positivity)

def tent (x : Space 3) : ℝ := max 0 (1 - ‖x‖)

theorem tent_admissible : Admissible tent := by
  refine ⟨⟨0 + 1, ?_⟩, ?_, ⟨0, by simp [tent]⟩⟩
  · have h1 : LipschitzWith (0 + 1) fun x : Space 3 => (1 : ℝ) - ‖x‖ :=
      (LipschitzWith.const (1 : ℝ)).sub (lipschitzWith_one_norm (E := Space 3))
    exact h1.const_max 0
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space 3) 1)
    intro x hx
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    simp only [tent]
    exact max_eq_left (by linarith)

theorem hydrogen_ground_ge : -(1 / 2) ≤ groundEnergy (oneElectronProblem (1 / 2) 1 1) := by
  apply le_ground (oneElectronProblem (1 / 2) 1 1) ⟨tent, tent_admissible⟩
  intro φ hφ
  have hN := normSq_pos hφ
  have hlow := hydrogen_form_lower hφ
  unfold rayleigh
  simp only [oneElectronProblem]
  rw [le_div_iff₀ hN]
  unfold oneElectronEnergy normSq integ
  linarith

end

end RecognitionPhysics.Derivation.Foundation.HydrogenLowerBound
