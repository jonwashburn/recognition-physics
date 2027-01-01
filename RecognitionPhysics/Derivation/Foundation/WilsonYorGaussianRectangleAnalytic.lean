import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRectangleAnalytic

open Complex
open Set
open Filter
open scoped Topology Interval
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRectangleCauchy
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension

private theorem polePlus_ne_poleMinus {x : ℝ} (hx : x ≠ 0) :
    polePlus x ≠ poleMinus x := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [polePlus, poleMinus] at hr
  apply hx
  linarith

private theorem gaussianNumerator_differentiableAt {t : ℝ} (ht : 0 < t) (z : ℂ) :
    DifferentiableAt ℂ (gaussianContourNumerator t) z := by
  have htc : (2 * (t : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num) (ne_of_gt ht))
  unfold gaussianContourNumerator
  fun_prop (disch := aesop)

private theorem denominator_continuousAt (x : ℝ) (z : ℂ) :
    ContinuousAt (denominator x) z := by
  unfold denominator
  fun_prop

private theorem denominator_eventually_ne {x : ℝ} {z : ℂ}
    (hden : denominator x z ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝 z, denominator x w ≠ 0 := by
  exact (denominator_continuousAt x z).eventually (isOpen_ne.mem_nhds hden)

theorem differentiableAt_gaussianRegularizedKernelExtension_of_regular
    {x t : ℝ} {z : ℂ} (ht : 0 < t)
    (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    DifferentiableAt ℂ (gaussianRegularizedKernelExtension x t) z := by
  have hraw := differentiableAt_regularizedKernel
    (N := gaussianContourNumerator t) (x := x)
    (rPlus := gaussianPlusResidueValue x t)
    (rMinus := gaussianMinusResidueValue x t)
    (gaussianNumerator_differentiableAt ht z) hzPlus hzMinus hden
  apply hraw.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hzPlus, eventually_ne_nhds hzMinus,
      denominator_eventually_ne hden] with w hwPlus hwMinus hwden
  exact gaussianRegularizedKernelExtension_eq_raw (t := t) hwPlus hwMinus hwden

theorem continuousAt_gaussianRegularizedKernelExtension_of_regular
    {x t : ℝ} {z : ℂ} (ht : 0 < t)
    (hzPlus : z ≠ polePlus x) (hzMinus : z ≠ poleMinus x)
    (hden : denominator x z ≠ 0) :
    ContinuousAt (gaussianRegularizedKernelExtension x t) z :=
  (differentiableAt_gaussianRegularizedKernelExtension_of_regular ht hzPlus hzMinus hden).continuousAt

theorem continuousAt_gaussianRegularizedKernelExtension_plus
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    ContinuousAt (gaussianRegularizedKernelExtension x t) (polePlus x) :=
  (analyticAt_gaussianRegularizedKernelExtension_plus hx ht).continuousAt

theorem continuousAt_gaussianRegularizedKernelExtension_minus
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    ContinuousAt (gaussianRegularizedKernelExtension x t) (poleMinus x) :=
  (analyticAt_gaussianRegularizedKernelExtension_minus hx ht).continuousAt

theorem differentiableOn_gaussianRegularizedKernelExtension
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) {s : Set ℂ}
    (hzeros : ∀ z ∈ s,
      z = polePlus x ∨ z = poleMinus x ∨ denominator x z ≠ 0) :
    DifferentiableOn ℂ (gaussianRegularizedKernelExtension x t) s := by
  intro z hz
  rcases hzeros z hz with rfl | rfl | hden
  · exact (analyticAt_gaussianRegularizedKernelExtension_plus hx ht).differentiableAt.differentiableWithinAt
  · exact (analyticAt_gaussianRegularizedKernelExtension_minus hx ht).differentiableAt.differentiableWithinAt
  · exact (differentiableAt_gaussianRegularizedKernelExtension_of_regular ht
      (by intro h; subst z; simpa [denominator_polePlus] using hden)
      (by intro h; subst z; simpa [denominator_poleMinus] using hden) hden).differentiableWithinAt

theorem continuousOn_gaussianRegularizedKernelExtension
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) {s : Set ℂ}
    (hzeros : ∀ z ∈ s,
      z = polePlus x ∨ z = poleMinus x ∨ denominator x z ≠ 0) :
    ContinuousOn (gaussianRegularizedKernelExtension x t) s := by
  intro z hz
  rcases hzeros z hz with rfl | rfl | hden
  · exact (continuousAt_gaussianRegularizedKernelExtension_plus hx ht).continuousWithinAt
  · exact (continuousAt_gaussianRegularizedKernelExtension_minus hx ht).continuousWithinAt
  · exact (continuousAt_gaussianRegularizedKernelExtension_of_regular ht
      (by intro h; subst z; simpa [denominator_polePlus] using hden)
      (by intro h; subst z; simpa [denominator_poleMinus] using hden) hden).continuousWithinAt

theorem integral_boundary_rect_gaussianRegularizedKernelExtension_eq_zero
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) {z w : ℂ}
    (hclosed : ∀ q ∈ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]),
      q = polePlus x ∨ q = poleMinus x ∨ denominator x q ≠ 0)
    (hopen : ∀ q ∈ (Ioo (min z.re w.re) (max z.re w.re) ×ℂ
        Ioo (min z.im w.im) (max z.im w.im)),
      q = polePlus x ∨ q = poleMinus x ∨ denominator x q ≠ 0) :
    (∫ u : ℝ in z.re..w.re,
        gaussianRegularizedKernelExtension x t (u + z.im * I)) -
      (∫ u : ℝ in z.re..w.re,
        gaussianRegularizedKernelExtension x t (u + w.im * I)) +
      I • (∫ v : ℝ in z.im..w.im,
        gaussianRegularizedKernelExtension x t (w.re + v * I)) -
      I • (∫ v : ℝ in z.im..w.im,
        gaussianRegularizedKernelExtension x t (z.re + v * I)) = 0 := by
  exact Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (gaussianRegularizedKernelExtension x t) z w
    (continuousOn_gaussianRegularizedKernelExtension hx ht hclosed)
    (differentiableOn_gaussianRegularizedKernelExtension hx ht hopen)

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRectangleAnalytic
