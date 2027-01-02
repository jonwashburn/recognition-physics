import RecognitionPhysics.Derivation.Quantum.QubitWeakSignal

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

/-- The linear guarantee improves both previous upper bounds near zero signal. -/
theorem sharper {D : ℝ} (hp : 0 < |1-D|) (hs : |1-D| < cosine/2) :
    tangent |1-D| < curve D := by
  have h₁ := mul_pos (sub_pos.mpr hs) (add_pos (half_pos cosine_pos) hp)
  have h₂ := mul_pos (sub_pos.mpr hs) hp
  have hc := mul_pos cosine_pos hp
  unfold tangent curve
  apply lt_min <;> nlinarith only [h₁, h₂, hc, cosine_sq, sq_abs (1-D)]

/-- A binary output already forces the linear term. -/
theorem binary_gap {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1/2) :
    tangent (η*cosine) - (η*cosine)^2/4 ≤ binaryCurve η := by
  let r := Real.sqrt (1-η)
  have hr : r^2 = 1-η := Real.sq_sqrt (by linarith)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : 7/10 ≤ r := by nlinarith
  have hr₂ : 1/2 ≤ r^2 := by linarith
  have hr₃ := mul_le_mul_of_nonneg_right hr₁ (sq_nonneg r)
  have hr₄ := mul_le_mul_of_nonneg_right hr₂ (sq_nonneg r)
  have hpoly : r^2+4*r+5 ≤ (1+r)^4 := by nlinarith only [hr₂,hr₃,hr₄]
  have hg := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (1-r))
  have hk : ¬ 1-η ≤ η^2 := by nlinarith
  rw [binaryCurve,if_neg hk, tangent, mul_left_comm, cosine_sq, mul_pow,
    show cosine^2 = 1/2 from (sq _).trans cosine_sq]
  change _ ≤ 1 - 1/(1+r)^2
  rw [show η = 1-r^2 by linarith]
  field_simp
  linarith only [hg]

theorem upper_optimum {D : ℝ} (hd : |1-D| ≤ 1) :
    optimum D ≤ tangent |1-D| := by
  have hh : tangent |1-D| ∈ {t | Budget D t} := @uniform D
  have hl : ∀ t ∈ {t | Budget D t}, envelope D ≤ t := fun _ h => lower_bound hd h
  exact csInf_le ⟨_,fun _ h => hl _ h⟩ hh

theorem near_zero {D : ℝ} (hs : |1-D| ≤ cosine/2) :
    tangent |1-D| - |1-D|^2/4 ≤ envelope D := by
  have hk : |1-D| ≤ cosine := by linarith [cosine_pos]
  rw [envelope, if_pos hk]
  have hu : |1-D| / cosine ≤ 1/2 := (div_le_iff₀ cosine_pos).mpr (by linarith)
  have hb := binary_gap (div_nonneg (abs_nonneg _) cosine_pos.le) hu
  rw [div_mul_cancel₀ _ cosine_pos.ne'] at hb
  exact hb.trans (le_max_right _ _)


theorem restricted_interval {D : ℝ} (hs : |1-D| ≤ cosine/2) :
    tangent |1-D| - |1-D|^2/4 ≤ optimum D ∧ optimum D ≤ tangent |1-D| := by
  have hu : |1-D| ≤ 1 := by nlinarith [cosine_sq]
  exact ⟨(near_zero hs).trans (optimum_bounds hu).1,upper_optimum hu⟩

theorem full_interval {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ cosine/2) :
    tangent q - q^2/4 ≤ fullOptimum (1-q) ∧ fullOptimum (1-q) ≤ tangent q := by
  have hu : 0 ≤ 1-q := by nlinarith [cosine_sq]
  have he : |1-(1-q)| = q := by rw [sub_sub_cancel,abs_of_nonneg hq]
  have hd : |1-(1-q)| ≤ cosine/2 := he.le.trans hs
  have h := full_optimum_bounds hu (sub_le_self _ hq)
  have hl := (near_zero hd).trans h.1
  have hr := h.2.1.trans (restricted_interval hd).2
  rw [he] at hl hr
  exact ⟨hl,hr⟩

/-- Even if full effect access is required and only an arbitrarily short
    interval of small signals is tested, no larger slope works. -/
theorem sharp_full_slope {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest {c : ℝ | ∀ q, 0 ≤ q → q ≤ δ → q ≤ 1 →
      FullBudget (1-q) (3/4 - c*q)} (cosine/4) := by
  constructor
  · intro q hp _ _
    have he : tangent |1-(1-q)| = 3/4 - cosine/4*q := by
      rw [sub_sub_cancel, abs_of_nonneg hp, tangent]
      ring
    rw [← he]
    exact @budget_full (1-q) _ (@uniform (1-q))
  · intro c hc
    by_contra! h
    let q := min δ (min (cosine/2) (c-cosine/4))
    have hp : 0 < q := lt_min hδ (lt_min (half_pos cosine_pos) (sub_pos.mpr h))
    have hd : q ≤ δ := min_le_left _ _
    have hs : q ≤ cosine/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hm : q ≤ c-cosine/4 := (min_le_right _ _).trans (min_le_right _ _)
    have hu : q ≤ 1 := by nlinarith [cosine_sq]
    have he : |1-(1-q)| = q := by rw [sub_sub_cancel,abs_of_nonneg hp.le]
    have hl := (near_zero (he.le.trans hs)).trans
      (full_lower_bound (sub_nonneg.mpr hu) (sub_le_self _ hp.le) (hc q hp.le hd hu))
    rw [he,tangent] at hl
    nlinarith only [hl, mul_le_mul_of_nonneg_right hm hp.le, mul_pos hp hp]

/-- Largest possible coefficient for a single affine bound in absolute signal. -/
theorem sharp_slope :
    IsGreatest {c : ℝ | ∀ D, Budget D (3/4 - c*|1-D|)} (cosine/4) := by
  constructor
  · intro D
    rw [show 3/4 - cosine/4*|1-D| = tangent |1-D| by unfold tangent; ring]
    exact uniform _
  · intro c hc
    apply (sharp_full_slope (δ := 1) one_pos).2
    intro q hq _ _
    have hb : FullBudget (1-q) (3/4 - c*|1-(1-q)|) := @budget_full _ _ (hc (1-q))
    rw [sub_sub_cancel,abs_of_nonneg hq] at hb
    exact @hb

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
