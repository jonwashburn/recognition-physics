import RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison

namespace RecognitionPhysics.Derivation.Foundation.WilsonOneDimensionalInverse
open WilsonConditionalInverseComparison
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem operator_on_generator
    (A : E →ₗ[ℝ] E) (e : E) (he : e ≠ 0)
    (hspan : ∀ x : E, ∃ c : ℝ, x = c • e) :
    A e = (⟪e,A e⟫_ℝ / ‖e‖ ^ 2) • e := by
  obtain ⟨c,hc⟩ := hspan (A e)
  rw [hc, inner_smul_right, real_inner_self_eq_norm_sq]
  have hn : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  rw [mul_div_cancel_right₀ c hn]

theorem inverse_on_generator
    (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (e : E) (he : e ≠ 0)
    (hspan : ∀ x : E, ∃ c : ℝ, x = c • e) :
    inverse A hA e = (‖e‖ ^ 2 / ⟪e,A e⟫_ℝ) • e := by
  have hk : ⟪e,A e⟫_ℝ ≠ 0 := (hA e he).ne'
  have hn : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  symm
  apply inverse_unique A hA
  have hc : (‖e‖ ^ 2 / ⟪e,A e⟫_ℝ) * (⟪e,A e⟫_ℝ / ‖e‖ ^ 2) = 1 := by
    field_simp
  rw [map_smul]
  calc
    (‖e‖ ^ 2 / ⟪e,A e⟫_ℝ) • A e =
        (‖e‖ ^ 2 / ⟪e,A e⟫_ℝ) • ((⟪e,A e⟫_ℝ / ‖e‖ ^ 2) • e) :=
      congrArg (fun v => (‖e‖ ^ 2 / ⟪e,A e⟫_ℝ) • v)
        (operator_on_generator A e he hspan)
    _ = e := by rw [smul_smul, hc, one_smul]

theorem inverse_quadratic_generator
    (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (e : E) (he : e ≠ 0)
    (hspan : ∀ x : E, ∃ c : ℝ, x = c • e) :
    ⟪e,inverse A hA e⟫_ℝ = (‖e‖ ^ 2)^2 / ⟪e,A e⟫_ℝ := by
  rw [inverse_on_generator A hA e he hspan, inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonOneDimensionalInverse
