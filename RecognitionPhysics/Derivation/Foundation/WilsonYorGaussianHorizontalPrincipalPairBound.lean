import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPairBound

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair
noncomputable section

theorem norm_gaussianUpperPrincipalPart_pair_le
    {x t y : ℝ} (hyPlus : y ≠ x) (hyMinus : y ≠ -x)
    (hlarge : 2 * |x| ≤ |y|) :
    ‖gaussianUpperPrincipalPart x t y +
        gaussianUpperPrincipalPart x t (-y)‖ ≤
      8 * ‖gaussianMinusResidueValue x t -
          gaussianPlusResidueValue x t‖ * |x| / |y| ^ 2 := by
  rw [gaussianUpperPrincipalPart_pair hyPlus hyMinus]
  have h1 : (y : ℂ) - (x : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hyPlus
  have h2r : y + x ≠ 0 := by
    intro h
    apply hyMinus
    linarith
  have h2 : (y : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast h2r
  have hden : (y : ℂ) ^ 2 - (x : ℂ) ^ 2 ≠ 0 := by
    rw [show (y : ℂ) ^ 2 - (x : ℂ) ^ 2 =
      ((y : ℂ) - (x : ℂ)) * ((y : ℂ) + (x : ℂ)) by ring]
    exact mul_ne_zero h1 h2
  have hfactor : (y : ℂ) ^ 2 - (x : ℂ) ^ 2 =
      ((y : ℂ) - (x : ℂ)) * ((y : ℂ) + (x : ℂ)) := by ring
  have hnormden : ‖(y : ℂ) ^ 2 - (x : ℂ) ^ 2‖ =
      |y - x| * |y + x| := by
    rw [hfactor, norm_mul]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add]
    simp only [Complex.norm_real, Real.norm_eq_abs]
  have hminus : |y| - |x| ≤ |y - x| := by
    exact abs_sub_abs_le_abs_sub y x
  have hplus : |y| - |x| ≤ |y + x| := by
    have h := abs_sub_abs_le_abs_sub y (-x)
    simpa [abs_neg, sub_neg_eq_add] using h
  have hhalf : |y| / 2 ≤ |y| - |x| := by linarith
  have hprod : |y| ^ 2 / 4 ≤ |y - x| * |y + x| := by
    have hmhalf : |y| / 2 ≤ |y - x| := hhalf.trans hminus
    have hphalf : |y| / 2 ≤ |y + x| := hhalf.trans hplus
    have hmul := mul_le_mul hmhalf hphalf (by positivity : 0 ≤ |y| / 2)
      (abs_nonneg (y - x))
    nlinarith
  have hdenpos : 0 < ‖(y : ℂ) ^ 2 - (x : ℂ) ^ 2‖ := by
    exact norm_pos_iff.mpr hden
  rw [norm_div, norm_mul, norm_mul, hnormden]
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
  have hyne : y ≠ 0 := by
    intro hy
    have hx0 : x = 0 := by
      rw [hy] at hlarge
      simp only [abs_zero] at hlarge
      have hax : |x| = 0 := by nlinarith [abs_nonneg x]
      exact abs_eq_zero.mp hax
    apply hden
    simp [hy, hx0]
  have hypos : 0 < |y| ^ 2 := by
    have : 0 < |y| := abs_pos.mpr hyne
    positivity
  have hdenpos' : 0 < |y - x| * |y + x| := by
    rw [← hnormden]
    exact hdenpos
  apply (div_le_div_iff₀ hdenpos' hypos).2
  have hscaled := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (norm_nonneg (gaussianMinusResidueValue x t -
      gaussianPlusResidueValue x t)) (abs_nonneg x))
  nlinarith [hscaled]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPairBound
