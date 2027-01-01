import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer

namespace RecognitionPhysics.Derivation.Foundation.WilsonAffineSourceResponse
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open scoped InnerProductSpace BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem affine_response_numerator
    (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h q : E) (c : ℝ) (hnew : StrictPositive (update A z c))
    (hd : 1 + c * ⟪z, inverse A hA z⟫_ℝ ≠ 0) :
    ⟪q, inverse (update A z c) hnew h⟫_ℝ =
      (⟪q, inverse A hA h⟫_ℝ +
        c * (⟪z, inverse A hA z⟫_ℝ * ⟪q, inverse A hA h⟫_ℝ -
          ⟪q, inverse A hA z⟫_ℝ * ⟪z, inverse A hA h⟫_ℝ)) /
        (1 + c * ⟪z, inverse A hA z⟫_ℝ) := by
  rw [inverse_update A hA z h c hnew hd, inner_sub_right, inner_smul_right]
  field_simp
  ring

theorem diagonal_affine_numerator_constant
    (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h : E) (c : ℝ) :
    ⟪z, inverse A hA h⟫_ℝ +
        c * (⟪z, inverse A hA z⟫_ℝ * ⟪z, inverse A hA h⟫_ℝ -
          ⟪z, inverse A hA z⟫_ℝ * ⟪z, inverse A hA h⟫_ℝ) =
      ⟪z, inverse A hA h⟫_ℝ := by
  ring

theorem native_affine_response
    (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h q : E) (b t : ℝ) (hb : 0 < b) (ht : 0 < t) (htb : t ≤ b)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x) :
    let hnew := update_strict_positive A hA z b t ht hdom
    let r := ⟪z, inverse A hA z⟫_ℝ
    let d := denominator b t r
    t / b ≤ d ∧ d ≤ 1 ∧ d ≠ 0 ∧
      ⟪q, inverse (update A z (t - b)) hnew h⟫_ℝ =
        (⟪q, inverse A hA h⟫_ℝ +
          (t - b) * (r * ⟪q, inverse A hA h⟫_ℝ -
            ⟪q, inverse A hA z⟫_ℝ * ⟪z, inverse A hA h⟫_ℝ)) / d := by
  intro hnew r d
  have hr := inverse_coordinate_bounds A hA z b hdom
  have hd := denominator_bounds b t r hb ht htb hr.1 hr.2
  have ha := affine_response_numerator A hA z h q (t - b) hnew hd.1.ne'
  refine ⟨hd.2.1, hd.2.2, hd.1.ne', ?_⟩
  simpa [denominator] using ha

end
end RecognitionPhysics.Derivation.Foundation.WilsonAffineSourceResponse
