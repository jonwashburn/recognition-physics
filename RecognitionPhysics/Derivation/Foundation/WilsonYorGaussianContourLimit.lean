import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedOneSidedVertical
import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftExtension

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianContourLimit

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedOneSidedVertical
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedLeftExtension
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension
open scoped Interval Topology
noncomputable section

theorem tendsto_horizontal_boundary_difference_nhds_zero
    {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    Tendsto
      (fun R : ℝ =>
        (∫ u : ℝ in (-R)..R,
            gaussianRegularizedKernelExtension x t ((u : ℂ) + (0 : ℂ) * I)) -
          (∫ u : ℝ in (-R)..R,
            gaussianRegularizedKernelExtension x t
              ((u : ℂ) + (Real.pi / 2 : ℂ) * I)))
      atTop (𝓝 0) := by
  let lower : ℝ → ℂ := fun R =>
    ∫ u : ℝ in (-R)..R,
      gaussianRegularizedKernelExtension x t ((u : ℂ) + (0 : ℂ) * I)
  let upper : ℝ → ℂ := fun R =>
    ∫ u : ℝ in (-R)..R,
      gaussianRegularizedKernelExtension x t
        ((u : ℂ) + (Real.pi / 2 : ℂ) * I)
  change Tendsto (fun R : ℝ => lower R - upper R) atTop (𝓝 0)
  let rightEdge : ℝ → ℂ := fun R =>
    ∫ v : ℝ in 0..(Real.pi / 2),
      gaussianRegularizedKernelExtension x t ((R : ℂ) + (v : ℂ) * I)
  let leftEdge : ℝ → ℂ := fun R =>
    ∫ v : ℝ in 0..(Real.pi / 2),
      gaussianRegularizedKernelExtension x t ((-R : ℂ) + (v : ℂ) * I)
  have hright : Tendsto rightEdge atTop (𝓝 0) := by
    dsimp [rightEdge]
    exact tendsto_gaussianRegularizedKernelExtension_right_vertical_oneSided_nhds_zero
      hx ht (by positivity)
  have hleft : Tendsto leftEdge atTop (𝓝 0) := by
    dsimp [leftEdge]
    exact tendsto_gaussianRegularizedKernelExtension_left_vertical_oneSided_nhds_zero
      hx ht (by positivity)
  have hIright : Tendsto (fun R : ℝ => (I : ℂ) • rightEdge R) atTop (𝓝 0) := by
    have h :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (I : ℂ)) atTop (𝓝 I)).smul hright
    simpa using h
  have hIleft : Tendsto (fun R : ℝ => (I : ℂ) • leftEdge R) atTop (𝓝 0) := by
    have h :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (I : ℂ)) atTop (𝓝 I)).smul hleft
    simpa using h
  have hvertical : Tendsto (fun R : ℝ => (I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R)
      atTop (𝓝 0) := by
    simpa using hIright.sub hIleft
  have hnegative : Tendsto (fun R : ℝ =>
      -((I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R)) atTop (𝓝 0) := by
    simpa using hvertical.neg
  have hEq : ∀ᶠ R : ℝ in atTop,
      lower R - upper R = -((I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hfinite := integral_boundary_upper_strip_gaussianRegularizedKernelExtension_eq_zero
      (x := x) (t := t) (R := R) hx ht (by linarith)
    have hfinite' :
        lower R - upper R + (I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R = 0 := by
      dsimp [lower, upper, rightEdge, leftEdge]
      simpa only [smul_eq_mul] using hfinite
    calc
      lower R - upper R =
          (lower R - upper R + (I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R) -
            ((I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R) := by ring
      _ = 0 - ((I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R) := by rw [hfinite']
      _ = -((I : ℂ) • rightEdge R - (I : ℂ) • leftEdge R) := by ring
  refine hnegative.congr' ?_
  filter_upwards [hEq] with R hR
  exact hR.symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianContourLimit
