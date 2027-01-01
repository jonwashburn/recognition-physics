import RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorContourKernel

open MeasureTheory
open Real
noncomputable section

theorem hasDerivAt_arctan_sinh_div_cosh (b x : ℝ) :
    HasDerivAt (fun y : ℝ => arctan (sinh y / cosh b))
      (cosh x / (cosh b) / (1 + (sinh x / cosh b) ^ 2)) x := by
  have hcb : cosh b ≠ 0 := (ne_of_gt (cosh_pos b))
  have harg : HasDerivAt (fun y : ℝ => sinh y / cosh b)
      (cosh x / cosh b) x := by
    simpa using (hasDerivAt_sinh x).div_const (cosh b)
  convert (hasDerivAt_arctan (sinh x / cosh b)).comp x harg using 1 <;>
    field_simp [hcb]

theorem hasDerivAt_cauchy_substitution (b x : ℝ) :
    HasDerivAt (fun y : ℝ => arctan (sinh y / cosh b))
      (cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)) x := by
  have h := hasDerivAt_arctan_sinh_div_cosh b x
  convert h using 1 <;> field_simp [ne_of_gt (cosh_pos b)] <;>
    ring_nf <;> rw [cosh_sq'] <;> ring

theorem interval_cauchy_substitution (b R : ℝ) :
    (∫ x in -R..R, cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)) =
      2 * arctan (sinh R / cosh b) := by
  let f : ℝ → ℝ := fun x => arctan (sinh x / cosh b)
  let g : ℝ → ℝ := fun x => cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt f (g x) x := by
    intro x hx
    exact hasDerivAt_cauchy_substitution b x
  have hgcont : Continuous g := by
    unfold g
    have hden : ∀ x : ℝ, cosh b ^ 2 + sinh x ^ 2 ≠ 0 := by
      intro x
      positivity
    apply Continuous.div₀
    · fun_prop
    · fun_prop
    · exact hden
  have hi : IntervalIntegrable g volume (-R) R :=
    hgcont.intervalIntegrable (μ := (volume : Measure ℝ)) (-R) R
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  rw [hfund]
  have hfR : f R = arctan (sinh R / cosh b) := rfl
  have hfneg : f (-R) = -arctan (sinh R / cosh b) := by
    simp only [f, Real.sinh_neg, neg_div, Real.arctan_neg]
  rw [hfR, hfneg]
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorContourKernel
