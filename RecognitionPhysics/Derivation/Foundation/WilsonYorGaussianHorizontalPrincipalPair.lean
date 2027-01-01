import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
noncomputable section

def gaussianUpperPrincipalPart (x t y : ℝ) : ℂ :=
  -gaussianPlusResidueValue x t / (y - x : ℂ) -
    gaussianMinusResidueValue x t / (y + x : ℂ)

theorem gaussianUpperPrincipalPart_pair
    {x t y : ℝ} (hyPlus : y ≠ x) (hyMinus : y ≠ -x) :
    gaussianUpperPrincipalPart x t y +
        gaussianUpperPrincipalPart x t (-y) =
      (gaussianMinusResidueValue x t - gaussianPlusResidueValue x t) *
        (2 * (x : ℂ)) / ((y : ℂ) ^ 2 - (x : ℂ) ^ 2) := by
  unfold gaussianUpperPrincipalPart
  have h1 : (y - x : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hyPlus
  have h2r : y + x ≠ 0 := by
    intro h
    apply hyMinus
    linarith
  have h2 : (y + x : ℂ) ≠ 0 := by
    exact_mod_cast h2r
  have h3 : ((-y : ℝ) - x : ℂ) ≠ 0 := by
    have h3r : -y - x ≠ 0 := by
      intro h
      apply h2r
      linarith
    exact_mod_cast h3r
  have h4 : ((-y : ℝ) + x : ℂ) ≠ 0 := by
    have h4r : -y + x ≠ 0 := by
      intro h
      apply hyPlus
      linarith
    exact_mod_cast h4r
  have hsq : (y : ℂ) ^ 2 - (x : ℂ) ^ 2 ≠ 0 := by
    have hfactor : (y : ℂ) ^ 2 - (x : ℂ) ^ 2 =
        ((y : ℂ) - (x : ℂ)) * ((y : ℂ) + (x : ℂ)) := by ring
    rw [hfactor]
    exact mul_ne_zero h1 h2
  field_simp [h1, h2, h3, h4, hsq]
  push_cast
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair
