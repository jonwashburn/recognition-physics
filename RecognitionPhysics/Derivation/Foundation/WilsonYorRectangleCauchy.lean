import RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy

open Complex
open Set
open scoped Topology Interval
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles

def regularizedKernel (N : ℂ → ℂ) (x : ℝ) (rPlus rMinus : ℂ) (z : ℂ) : ℂ :=
  N z / denominator x z - rPlus / (z - polePlus x) - rMinus / (z - poleMinus x)

theorem differentiableAt_regularizedKernel {N : ℂ → ℂ} {x : ℝ}
    {rPlus rMinus : ℂ} {z : ℂ}
    (hN : DifferentiableAt ℂ N z)
    (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    DifferentiableAt ℂ (regularizedKernel N x rPlus rMinus) z := by
  unfold regularizedKernel
  have hD : DifferentiableAt ℂ (denominator x) z := by
    unfold denominator
    fun_prop
  have hsubPlus : DifferentiableAt ℂ (fun w : ℂ => w - polePlus x) z :=
    differentiableAt_id.sub_const _
  have hsubMinus : DifferentiableAt ℂ (fun w : ℂ => w - poleMinus x) z :=
    differentiableAt_id.sub_const _
  exact (((hN.div hD hden).sub
    ((differentiableAt_const rPlus).div hsubPlus (by exact sub_ne_zero.mpr hzPlus))).sub
    ((differentiableAt_const rMinus).div hsubMinus (by exact sub_ne_zero.mpr hzMinus)))

theorem integral_boundary_rect_regularizedKernel_eq_zero
    {N : ℂ → ℂ} {x : ℝ} {rPlus rMinus : ℂ} {z w : ℂ}
    (hcont : ContinuousOn (regularizedKernel N x rPlus rMinus)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hdiff : DifferentiableOn ℂ (regularizedKernel N x rPlus rMinus)
      (Ioo (min z.re w.re) (max z.re w.re) ×ℂ
        Ioo (min z.im w.im) (max z.im w.im))) :
    (∫ u : ℝ in z.re..w.re,
        regularizedKernel N x rPlus rMinus (u + z.im * I)) -
      (∫ u : ℝ in z.re..w.re,
        regularizedKernel N x rPlus rMinus (u + w.im * I)) +
      I • (∫ v : ℝ in z.im..w.im,
        regularizedKernel N x rPlus rMinus (w.re + v * I)) -
      I • (∫ v : ℝ in z.im..w.im,
        regularizedKernel N x rPlus rMinus (z.re + v * I)) = 0 := by
  exact Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (regularizedKernel N x rPlus rMinus) z w hcont hdiff

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
