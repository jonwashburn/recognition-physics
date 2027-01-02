import RecognitionPhysics.Derivation.ConstantsOfNature.MixingPolarData

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

theorem slots {r : Reading} {m : Mixing} (h : Matches r m) :
    r.e3 = sin (m 1)^2 ∧ r.e2 = sin (m 0)^2 * cos (m 1)^2 ∧
      r.mu3 = sin (m 2)^2 * cos (m 1)^2 ∧
      r.mu1 = center (m 0) (m 1) (m 2) + 2 * arm (m 0) (m 1) (m 2) * cos (m 3) ∧
      r.j = strength (m 0) (m 1) (m 2) * sin (m 3) := by
  have he := sample_pack (m 0) (m 1) (m 2) (m 3)
  rw [pack_slots, h.2] at he
  rw [he]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem square_product_range (x y : ℝ) :
    sin x ^ 2 * cos y ^ 2 ∈ Set.Icc 0 (1 - sin y ^ 2) := by
  rw [← cos_square]
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),
    mul_le_of_le_one_left (sq_nonneg _) (sin_sq_le_one _)⟩

theorem bounds_of_match {r : Reading} {m : Mixing} (h : Matches r m) (lt : r.e3 < 1) :
    Bounds r := by
  obtain ⟨a,b,c,_⟩ := slots h
  refine ⟨a.symm ▸ sq_nonneg _, lt, ?_, ?_⟩
  · rw [a,b]
    exact square_product_range _ _
  · rw [a,c]
    exact square_product_range _ _

theorem recover_angles {r : Reading} {m : Mixing} (h : Matches r m) (lt : r.e3 < 1) :
    xOf r = m 0 ∧ yOf r = m 1 ∧ zOf r = m 2 := by
  obtain ⟨a,b,c,_⟩ := slots h
  have nh := ne_of_gt (sub_pos.mpr lt)
  unfold xOf yOf zOf
  rw [b, c, cos_square, ← a, mul_div_cancel_right₀ _ nh, mul_div_cancel_right₀ _ nh, a]
  exact ⟨angleOf_inverse h.1.1, angleOf_inverse h.1.2.1, angleOf_inverse h.1.2.2.1⟩

theorem polar_components {r : Reading} {m : Mixing} (h : Matches r m)
    (lt : r.e3 < 1) :
    (residual r).re = size r * cos (m 3) ∧ (residual r).im = size r * sin (m 3) := by
  obtain ⟨a,_,_,d,e⟩ := slots h
  obtain ⟨x,y,z⟩ := recover_angles h lt
  simp only [residual, size, x, y, z, a, d, e, strength, cos_square]
  exact ⟨by ring,True.intro⟩

theorem circle_of_match {r : Reading} {m : Mixing} (h : Matches r m)
    (lt : r.e3 < 1) : Circle r := by
  obtain ⟨a,b⟩ := polar_components h lt
  unfold Circle
  rw [Complex.norm_def, Complex.normSq_apply, a, b]
  have e : size r * cos (m 3) * (size r * cos (m 3)) +
      size r * sin (m 3) * (size r * sin (m 3)) = size r ^ 2 := by
    linear_combination size r ^ 2 * sin_sq_add_cos_sq (m 3)
  rw [e, sqrt_sq (size_nonneg r)]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
