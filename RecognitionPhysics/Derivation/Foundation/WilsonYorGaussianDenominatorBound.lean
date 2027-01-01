import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianBoundaryEnvelope

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound

open Complex
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles

private theorem sq_norm_cosh_vertical (R y : ℝ) :
    ‖Complex.cosh ((R : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      (Real.sinh R) ^ 2 + (Real.cos y) ^ 2 := by
  rw [Complex.sq_norm]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh R, ← Complex.ofReal_sinh R, ← Complex.ofReal_cos y,
    ← Complex.ofReal_sin y]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring_nf
  nlinarith [Real.cosh_sq_sub_sinh_sq R, Real.sin_sq_add_cos_sq y]

private theorem sinh_le_norm_cosh_vertical {R y : ℝ} (hR : 0 ≤ R) :
    Real.sinh R ≤ ‖Complex.cosh ((R : ℂ) + (y : ℂ) * I)‖ := by
  have hs : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  have hn : 0 ≤ ‖Complex.cosh ((R : ℂ) + (y : ℂ) * I)‖ := norm_nonneg _
  have hsq := sq_norm_cosh_vertical R y
  nlinarith [sq_nonneg (Real.cos y)]

private theorem norm_cosh_vertical_ge_sinh {R y : ℝ} (hR : 0 ≤ R) :
    Real.sinh R ≤ ‖Complex.cosh ((R : ℂ) + (y : ℂ) * I)‖ :=
  sinh_le_norm_cosh_vertical hR

theorem norm_denominator_vertical_lower {x R y : ℝ} (hR : 0 ≤ R) :
    Real.sinh (2 * R) - Real.cosh (2 * x) ≤
      ‖denominator x ((R : ℂ) + (y : ℂ) * I)‖ := by
  unfold denominator
  have hnorm := norm_sub_norm_le
      (Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)))
      (-(Complex.cosh (2 * (x : ℂ))))
  have hreverse :
      ‖Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I))‖ -
          ‖-(Complex.cosh (2 * (x : ℂ)))‖ ≤
        ‖Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)) -
          (-(Complex.cosh (2 * (x : ℂ))))‖ := by
    exact hnorm
  have hreal :
      ‖Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I))‖ ≥ Real.sinh (2 * R) := by
    have hz : 2 * ((R : ℂ) + (y : ℂ) * I) =
        ((2 * R : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hz]
    exact norm_cosh_vertical_ge_sinh (R := 2 * R) (y := 2 * y) (by linarith)
  have hconst : ‖-(Complex.cosh (2 * (x : ℂ)))‖ = Real.cosh (2 * x) := by
    have hc : Complex.cosh (2 * (x : ℂ)) = (Real.cosh (2 * x) : ℂ) := by
      rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by norm_num]
      rw [← Complex.ofReal_cosh]
    rw [norm_neg, hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)]
  rw [hconst] at hreverse
  have hdiff :
      ‖Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)) -
          (-(Complex.cosh (2 * (x : ℂ))))‖ =
        ‖Complex.cosh (2 * ((R : ℂ) + (y : ℂ) * I)) +
          Complex.cosh (2 * (x : ℂ))‖ := by
    congr 1
    ring
  rw [hdiff] at hreverse
  exact le_trans (sub_le_sub_right hreal _) hreverse

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound
