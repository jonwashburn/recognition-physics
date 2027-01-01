import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidueReality

open Complex
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open scoped ComplexConjugate
noncomputable section

theorem gaussianMinusResidueValue_eq_conj_plus
    {x t : ℝ} :
    gaussianMinusResidueValue x t = conj (gaussianPlusResidueValue x t) := by
  have hp : poleMinus x = -conj (polePlus x) := by
    have htwo : conj (2 : ℂ) = 2 := map_ofNat _ 2
    simp [poleMinus, polePlus, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    rw [htwo]
    norm_num [Complex.star_def]
    ring_nf
  have harg : -((poleMinus x) ^ 2) / (2 * (t : ℂ)) =
      conj (-((polePlus x) ^ 2) / (2 * (t : ℂ))) := by
    rw [hp]
    simp only [map_neg, map_div₀, map_pow, map_mul, Complex.conj_ofReal,
      Complex.conj_ofNat]
    norm_num [Complex.star_def]
  rw [gaussianMinusResidueValue, gaussianPlusResidueValue, harg, map_mul, ← Complex.exp_conj]
  congr 1
  simp [map_div₀]
  exact (map_ofNat _ 4).symm

theorem gaussianResidueSum_im_eq_zero {x t : ℝ} :
    (gaussianPlusResidueValue x t + gaussianMinusResidueValue x t).im = 0 := by
  rw [gaussianMinusResidueValue_eq_conj_plus]
  simp

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidueReality
