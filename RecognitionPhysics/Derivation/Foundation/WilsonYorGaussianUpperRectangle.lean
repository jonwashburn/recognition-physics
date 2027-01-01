import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianStripZeros

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle

open Complex Set
open scoped Topology Interval
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRectangleAnalytic
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianStripZeros
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRegularizedAnalyticExtension

set_option maxHeartbeats 1000000 in
private theorem upper_closed_zero_free_off_poles
    {x R : ℝ} (hx : x ≠ 0) (hR : 0 < R) :
    ∀ q : ℂ, q.re ∈ uIcc (-R) R → q.im ∈ uIcc 0 (Real.pi / 2) →
      q = polePlus x ∨ q = poleMinus x ∨ denominator x q ≠ 0 := by
  intro q hqre_mem hqim_mem
  have hqre : -R ≤ q.re ∧ q.re ≤ R := by
    rw [uIcc_of_le (by linarith : -R ≤ R)] at hqre_mem
    exact hqre_mem
  have hqim : 0 ≤ q.im ∧ q.im ≤ Real.pi / 2 := by
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hqim_mem
    exact hqim_mem
  by_cases hplus : q = polePlus x
  · exact Or.inl hplus
  by_cases hminus : q = poleMinus x
  · exact Or.inr (Or.inl hminus)
  right
  right
  intro hzero
  have hq_repr : q = (q.re : ℂ) + (q.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hzero' : denominator x ((q.re : ℂ) + (q.im : ℂ) * I) = 0 := by
    rw [hq_repr] at hzero
    exact hzero
  have hclass :=
    (denominator_zero_on_closed_upper_strip_iff (x := x) (u := q.re) (v := q.im)
      hqim.1 hqim.2).mp hzero'
  rcases hclass with ⟨hv, hu | hu⟩
  · apply hplus
    apply Complex.ext
    · simp [polePlus, hv, hu]
    · simp [polePlus, hv, hu]
  · apply hminus
    apply Complex.ext
    · simp [poleMinus, hv, hu]
    · simp [poleMinus, hv, hu]

set_option maxHeartbeats 1000000 in
private theorem upper_open_zero_free_off_poles
    {x R : ℝ} (hR : 0 < R) :
    ∀ q : ℂ, q.re ∈ Ioo (-R) R → q.im ∈ Ioo 0 (Real.pi / 2) →
      q = polePlus x ∨ q = poleMinus x ∨ denominator x q ≠ 0 := by
  intro q hqre hqim
  right
  right
  have hq_repr : q = (q.re : ℂ) + (q.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hq_repr]
  exact denominator_ne_zero_on_open_upper_strip (x := x) (u := q.re) (v := q.im)
    hqim.1 hqim.2

theorem integral_boundary_upper_strip_gaussianRegularizedKernelExtension_eq_zero
    {x t R : ℝ} (hx : x ≠ 0) (ht : 0 < t) (hR : 0 < R) :
    (∫ u : ℝ in (-R)..R,
        gaussianRegularizedKernelExtension x t (u + 0 * I)) -
      (∫ u : ℝ in (-R)..R,
        gaussianRegularizedKernelExtension x t (u + (Real.pi / 2) * I)) +
      I • (∫ v : ℝ in 0..(Real.pi / 2),
        gaussianRegularizedKernelExtension x t (R + v * I)) -
      I • (∫ v : ℝ in 0..(Real.pi / 2),
        gaussianRegularizedKernelExtension x t (-R + v * I)) = 0 := by
  let z : ℂ := (-R : ℂ)
  let w : ℂ := (R : ℂ) + (Real.pi / 2 : ℂ) * I
  have h := integral_boundary_rect_gaussianRegularizedKernelExtension_eq_zero
    (x := x) (t := t) hx ht (z := z) (w := w)
    (hclosed := by
      intro q hq
      have hq' := Complex.mem_reProdIm.mp hq
      have hqre : q.re ∈ uIcc (-R) R := by
        simpa [z, w, uIcc_of_le (by linarith : -R ≤ R)] using hq'.1
      have hqim : q.im ∈ uIcc 0 (Real.pi / 2) := by
        simpa [z, w, uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hq'.2
      exact upper_closed_zero_free_off_poles hx hR q hqre hqim)
    (hopen := by
      intro q hq
      have hq' := Complex.mem_reProdIm.mp hq
      have hqre : q.re ∈ Ioo (-R) R := by
        simpa [z, w, min_eq_left (by linarith : -R ≤ R),
          max_eq_right (by linarith : -R ≤ R)] using hq'.1
      have hqim : q.im ∈ Ioo 0 (Real.pi / 2) := by
        simpa [z, w, min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
          max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] using hq'.2
      exact upper_open_zero_free_off_poles hR q hqre hqim)
  simpa [z, w] using h

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianUpperRectangle
