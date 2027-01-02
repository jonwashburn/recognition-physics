import RecognitionPhysics.Derivation.ConstantsOfNature.MixingChart

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

def angleOf (u : ℝ) : ℝ := arcsin (√u)

theorem sin_nonneg_angle {x : ℝ} (h : Angle x) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])

theorem cos_nonneg_angle {x : ℝ} (h : Angle x) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos], h.2⟩

theorem angleOf_angle (u : ℝ) : Angle (angleOf u) :=
  ⟨arcsin_nonneg.mpr (sqrt_nonneg _), arcsin_le_pi_div_two _⟩

theorem angleOf_inverse {x : ℝ} (h : Angle x) : angleOf (sin x ^ 2) = x := by
  rw [angleOf, sqrt_sq (sin_nonneg_angle h)]
  exact arcsin_sin (by linarith [h.1,pi_pos]) h.2

theorem angleOf_square {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    sin (angleOf u) ^ 2 = u := by
  rw [angleOf, sin_arcsin (by linarith [sqrt_nonneg u]) (sqrt_le_one.mpr h.2), sq_sqrt h.1]

theorem cos_square (x : ℝ) : cos x ^ 2 = 1 - sin x ^ 2 := by
  linarith [sin_sq_add_cos_sq x]

theorem strength_nonneg {x y z : ℝ} (a : Angle x) (b : Angle y) (c : Angle z) :
    0 ≤ strength x y z := by
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (sin_nonneg_angle a) (cos_nonneg_angle c))
    (mul_nonneg (mul_nonneg (cos_nonneg_angle a) (sin_nonneg_angle c)) (sin_nonneg_angle b)))

theorem interior_sines {x : ℝ} (a : Angle x) :
    sin x ≠ 0 ∧ cos x ≠ 0 ↔ x ∈ Set.Ioo 0 (π/2) := by
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨lt_of_le_of_ne a.1 ?_,lt_of_le_of_ne a.2 ?_⟩
    · rintro rfl
      exact hs sin_zero
    · rintro rfl
      exact hc cos_pi_div_two
  · rintro ⟨h,k⟩
    exact ⟨ne_of_gt (sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])),
      ne_of_gt (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], k⟩)⟩

theorem strength_iff {x y z : ℝ} (a : Angle x) (b : Angle y) (c : Angle z) :
    0 < strength x y z ↔
      x ∈ Set.Ioo 0 (π/2) ∧ y ∈ Set.Ioo 0 (π/2) ∧ z ∈ Set.Ioo 0 (π/2) := by
  rw [lt_iff_le_and_ne, and_iff_right (strength_nonneg a b c), ne_comm,
    ← interior_sines a, ← interior_sines b, ← interior_sines c]
  simp only [strength, arm, pow_two, mul_ne_zero_iff]
  tauto

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
