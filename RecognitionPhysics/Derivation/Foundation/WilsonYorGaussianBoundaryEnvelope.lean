import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianAnalyticRemovable

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianBoundaryEnvelope

open Complex
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues

private theorem norm_sinh_le_exp_norm (z : ℂ) :
    ‖Complex.sinh z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sinh]
  calc
    ‖(Complex.exp z - Complex.exp (-z)) / 2‖ ≤
        (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / ‖(2 : ℂ)‖ := by
          rw [norm_div]
          gcongr
          exact norm_sub_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / ‖(2 : ℂ)‖ := by
          gcongr
          · exact Complex.norm_exp_le_exp_norm z
          · have h := Complex.norm_exp_le_exp_norm (-z)
            simpa [norm_neg] using h
    _ = Real.exp ‖z‖ := by norm_num

private theorem norm_cosh_le_exp_norm (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cosh]
  calc
    ‖(Complex.exp z + Complex.exp (-z)) / 2‖ ≤
        (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / ‖(2 : ℂ)‖ := by
          rw [norm_div]
          gcongr
          exact norm_add_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / ‖(2 : ℂ)‖ := by
          gcongr
          · exact Complex.norm_exp_le_exp_norm z
          · have h := Complex.norm_exp_le_exp_norm (-z)
            simpa [norm_neg] using h
    _ = Real.exp ‖z‖ := by norm_num

private theorem norm_sinh_mul_cosh_le (z : ℂ) :
    ‖Complex.sinh z * Complex.cosh z‖ ≤ Real.exp (2 * ‖z‖) := by
  rw [norm_mul]
  have hs := norm_sinh_le_exp_norm z
  have hc := norm_cosh_le_exp_norm z
  calc
    ‖Complex.sinh z‖ * ‖Complex.cosh z‖ ≤
        Real.exp ‖z‖ * Real.exp ‖z‖ := mul_le_mul hs hc (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (2 * ‖z‖) := by rw [← Real.exp_add]; congr 1 <;> ring

private theorem norm_vertical_arg_le (R y : ℝ) :
    ‖(R : ℂ) + (y : ℂ) * I‖ ≤ |R| + |y| := by
  calc
    ‖(R : ℂ) + (y : ℂ) * I‖ ≤ ‖(R : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    _ = |R| + |y| := by
      simp only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_I]
      ring

private theorem vertical_gaussian_exponent_re (R y t : ℝ) (ht : 0 < t) :
    (-( ((R : ℂ) + (y : ℂ) * I) ^ 2) / (2 * (t : ℂ))).re =
      (-R ^ 2 + y ^ 2) / (2 * t) := by
  simp [Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, I_sq, pow_two]
  field_simp [ne_of_gt ht] <;> ring

theorem norm_gaussianContourNumerator_vertical {R y t : ℝ} (ht : 0 < t) :
    ‖gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) := by
  let z : ℂ := (R : ℂ) + (y : ℂ) * I
  change ‖gaussianContourNumerator t z‖ ≤
    Real.exp (2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t))
  rw [gaussianContourNumerator, norm_mul, norm_mul, Complex.norm_exp]
  have hs := norm_sinh_mul_cosh_le z
  have hz := norm_vertical_arg_le R y
  calc
    ‖Complex.sinh z‖ * ‖Complex.cosh z‖ *
        Real.exp ((-(z ^ 2) / (2 * (t : ℂ))).re) ≤
        Real.exp (2 * ‖z‖) *
        Real.exp ((-(z ^ 2) / (2 * (t : ℂ))).re) := by
      rw [← norm_mul]
      exact mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _ ≤ Real.exp (2 * (|R| + |y|)) *
        Real.exp ((-(z ^ 2) / (2 * (t : ℂ))).re) := by
      gcongr
    _ = Real.exp (2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [z]
      rw [vertical_gaussian_exponent_re R y t ht]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianBoundaryEnvelope
