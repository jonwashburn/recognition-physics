import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPairBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTail

open Complex
open MeasureTheory
open Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPair
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPrincipalPairBound
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
noncomputable section

theorem integrableOn_gaussianUpperPrincipalPart_pair_tail {x t : ℝ} :
    IntegrableOn
      (fun y : ℝ => gaussianUpperPrincipalPart x t y +
        gaussianUpperPrincipalPart x t (-y))
      (Ioi (max 1 (2 * |x|))) := by
  let C : ℝ :=
    8 * ‖gaussianMinusResidueValue x t - gaussianPlusResidueValue x t‖ * |x|
  have hC : IntegrableOn
      (fun y : ℝ => C * y ^ (-(2 : ℝ))) (Ioi (max 1 (2 * |x|))) := by
    exact (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num)
      (by positivity)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => gaussianUpperPrincipalPart x t y +
        gaussianUpperPrincipalPart x t (-y))
      (volume.restrict (Ioi (max 1 (2 * |x|)))) := by
    unfold gaussianUpperPrincipalPart
    fun_prop
  refine hC.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hygt : max 1 (2 * |x|) < y := mem_Ioi.mp hy
  have hypos : 0 < y := lt_of_le_of_lt (by positivity) hygt
  have hlarge : 2 * |x| ≤ |y| := by
    rw [abs_of_pos hypos]
    exact (le_max_right 1 (2 * |x|)).trans (le_of_lt hygt)
  have hyPlus : y ≠ x := by
    intro h
    have hlarge' : 2 * |x| ≤ |x| := by simpa [h] using hlarge
    have hxabs : |x| = 0 := by linarith [abs_nonneg x]
    have hyzero : y = 0 := by simpa [abs_eq_zero.mp hxabs] using h
    linarith
  have hyMinus : y ≠ -x := by
    intro h
    have hlarge' : 2 * |x| ≤ |x| := by simpa [h, abs_neg] using hlarge
    have hxabs : |x| = 0 := by linarith [abs_nonneg x]
    have hyzero : y = 0 := by simpa [abs_eq_zero.mp hxabs] using h
    linarith
  have hb := norm_gaussianUpperPrincipalPart_pair_le
    (x := x) (t := t) (y := y) hyPlus hyMinus hlarge
  have hrpow : y ^ (-(2 : ℝ)) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hypos), Real.rpow_two]
  rw [abs_of_pos hypos] at hb
  rw [hrpow]
  simpa [C, div_eq_mul_inv] using hb

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianHorizontalPairedTail
