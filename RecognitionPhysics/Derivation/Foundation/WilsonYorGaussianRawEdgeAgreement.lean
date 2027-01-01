import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRawEdgeAgreement

open Complex Set
open MeasureTheory
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianStripZeros
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open scoped Interval Topology
noncomputable section

private def rawKernel (x t : ℝ) (z : ℂ) : ℂ :=
  regularizedKernel (gaussianContourNumerator t) x
    (gaussianPlusResidueValue x t) (gaussianMinusResidueValue x t) z

private theorem denominator_ne_zero_lower (x u : ℝ) :
    denominator x ((u : ℂ) + (0 : ℂ) * I) ≠ 0 := by
  intro hzero
  have hclass :=
    (denominator_zero_on_closed_upper_strip_iff (x := x) (u := u) (v := 0)
      (by norm_num) (by linarith [Real.pi_pos])).mp hzero
  linarith [Real.pi_pos, hclass.1]

private theorem lower_edge_extension_eq_raw (x t u : ℝ) :
    gaussianRegularizedKernelExtension x t ((u : ℂ) + (0 : ℂ) * I) =
      rawKernel x t ((u : ℂ) + (0 : ℂ) * I) := by
  simpa [rawKernel] using
    (gaussianRegularizedKernelExtension_eq_raw
      (x := x) (t := t) (z := (u : ℂ) + (0 : ℂ) * I)
      (by
        intro h
        have hi := congrArg Complex.im h
        have hi' : (0 : ℝ) = Real.pi / 2 := by simpa [polePlus] using hi
        linarith [Real.pi_pos, hi'])
      (by
        intro h
        have hi := congrArg Complex.im h
        have hi' : (0 : ℝ) = Real.pi / 2 := by simpa [poleMinus] using hi
        linarith [Real.pi_pos, hi'])
      (denominator_ne_zero_lower x u))

private theorem upper_edge_extension_eq_raw_of_ne
    {x t u : ℝ} (huPlus : u ≠ x) (huMinus : u ≠ -x) :
    gaussianRegularizedKernelExtension x t
        ((u : ℂ) + (Real.pi / 2 : ℂ) * I) =
      rawKernel x t ((u : ℂ) + (Real.pi / 2 : ℂ) * I) := by
  simpa [rawKernel] using
    (gaussianRegularizedKernelExtension_eq_raw
      (x := x) (t := t)
      (z := (u : ℂ) + (Real.pi / 2 : ℂ) * I)
      (by
        intro h
        apply huPlus
        have hr := congrArg Complex.re h
        simpa [polePlus] using hr)
      (by
        intro h
        apply huMinus
        have hr := congrArg Complex.re h
        simpa [poleMinus] using hr)
      (by
        intro hzero
        have hzero' : denominator x
            ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = 0 := by
          simpa only [ofReal_div, ofReal_ofNat] using hzero
        have hclass :=
          (denominator_zero_on_closed_upper_strip_iff (x := x) (u := u)
            (v := Real.pi / 2) (by positivity) (le_rfl)).mp hzero'
        rcases hclass with ⟨_, hu | hu⟩
        · exact huPlus hu
        · exact huMinus hu))

private theorem ae_ne_two_points (x : ℝ) :
    ∀ᵐ u : ℝ ∂(volume : Measure ℝ), u ≠ x ∧ u ≠ -x := by
  rw [MeasureTheory.ae_iff]
  have hset : {u : ℝ | ¬(u ≠ x ∧ u ≠ -x)} = {x} ∪ {-x} := by
    ext u
    simp only [mem_setOf_eq, not_and_or, mem_union, mem_singleton_iff]
    tauto
  rw [hset]
  exact measure_union_null (measure_singleton x) (measure_singleton (-x))

theorem intervalIntegral_lower_extension_eq_raw
    {x t R : ℝ} :
    (∫ u : ℝ in (-R)..R,
        gaussianRegularizedKernelExtension x t ((u : ℂ) + (0 : ℂ) * I)) =
      (∫ u : ℝ in (-R)..R,
        rawKernel x t ((u : ℂ) + (0 : ℂ) * I)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [] with u hu
  exact lower_edge_extension_eq_raw x t u

theorem intervalIntegral_upper_extension_eq_raw
    {x t R : ℝ} :
    (∫ u : ℝ in (-R)..R,
        gaussianRegularizedKernelExtension x t
          ((u : ℂ) + (Real.pi / 2 : ℂ) * I)) =
      (∫ u : ℝ in (-R)..R,
        rawKernel x t ((u : ℂ) + (Real.pi / 2 : ℂ) * I)) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_two_points x] with u hu hmem
  exact upper_edge_extension_eq_raw_of_ne hu.1 hu.2

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRawEdgeAgreement
