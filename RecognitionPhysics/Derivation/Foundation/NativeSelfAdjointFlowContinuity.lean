import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowContinuity

open Filter NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup
open NativeBoundedHamiltonianFlow
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem unitaryFlow_error_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (x : A.domain) :
    dist (approximateFlow A hA n t (x : E)) (unitaryFlow A hA t (x : E)) ≤
      |t| * dist (approximation A hA n (x : E)) (A x) := by
  have hl : Tendsto (fun m => dist (approximateFlow A hA n t (x : E))
      (approximateFlow A hA m t (x : E))) atTop
      (𝓝 (dist (approximateFlow A hA n t (x : E)) (unitaryFlow A hA t (x : E)))) :=
    tendsto_const_nhds.dist (unitaryFlow_tendsto A hA t (x : E))
  have hr : Tendsto (fun m => |t| * dist (approximation A hA n (x : E))
      (approximation A hA m (x : E))) atTop
      (𝓝 (|t| * dist (approximation A hA n (x : E)) (A x))) :=
    (tendsto_const_nhds.dist (approximation_tendsto A hA x)).const_mul |t|
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun m => approximateFlow_comparison A hA n m t (x : E))

theorem unitaryFlow_error_near_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (x : E) (y : A.domain) :
    dist (approximateFlow A hA n t x) (unitaryFlow A hA t x) ≤
      2 * dist x (y : E) + |t| * dist (approximation A hA n (y : E)) (A y) := by
  calc
    _ ≤ dist (approximateFlow A hA n t x) (approximateFlow A hA n t (y : E)) +
        (dist (approximateFlow A hA n t (y : E)) (unitaryFlow A hA t (y : E)) +
          dist (unitaryFlow A hA t (y : E)) (unitaryFlow A hA t x)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ ≤ dist x (y : E) +
        (|t| * dist (approximation A hA n (y : E)) (A y) + dist (y : E) x) := by
      rw [(approximateFlow A hA n t).isometry.dist_eq, (unitaryFlow A hA t).isometry.dist_eq]
      exact add_le_add le_rfl (add_le_add (unitaryFlow_error_domain A hA n t y) le_rfl)
    _ = _ := by rw [dist_comm (y : E) x]; ring

theorem approximateFlow_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ℝ) (hT : 0 ≤ T) (x : E) :
    TendstoUniformlyOn (fun n t => approximateFlow A hA n t x)
      (fun t => unitaryFlow A hA t x) atTop {t | |t| ≤ T} := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hA.dense_domain.exists_dist_lt x (by positivity : 0 < ε / 4)
  let v : A.domain := ⟨y, hy⟩
  have hδ : 0 < ε / (2 * (T + 1)) := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (approximation_tendsto A hA v)
    (ε / (2 * (T + 1))) hδ] with n hn
  intro t ht
  change |t| ≤ T at ht
  rw [dist_comm]
  have he := unitaryFlow_error_near_domain A hA n t x v
  have hsmall := (mul_lt_mul_of_pos_right hn (by positivity : 0 < 2 * (T + 1)))
  rw [div_mul_cancel₀ _ (by positivity : 2 * (T + 1) ≠ 0)] at hsmall
  have hmul := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ dist (approximation A hA n (v : E)) (A v) from dist_nonneg)
  change dist x (v : E) < ε / 4 at hxy
  nlinarith [show 0 ≤ dist (approximation A hA n (v : E)) (A v) from dist_nonneg]

theorem unitaryFlow_continuous (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    Continuous (fun t => unitaryFlow A hA t x) := by
  apply continuous_iff_continuousAt.2
  intro t
  have hN : {s : ℝ | |s| ≤ |t| + 1} ∈ 𝓝 t := by
    have hleft : -(|t| + 1) < t := by linarith [neg_abs_le t]
    have hright : t < |t| + 1 := by linarith [le_abs_self t]
    have he : {s : ℝ | |s| ≤ |t| + 1} = Set.Icc (-(|t| + 1)) (|t| + 1) := by
      apply Set.ext
      intro s
      exact (abs_le : |s| ≤ |t| + 1 ↔ -(|t| + 1) ≤ s ∧ s ≤ |t| + 1)
    rw [he]
    exact Icc_mem_nhds hleft hright
  have hcont := (approximateFlow_uniform A hA (|t| + 1) (by positivity) x).continuousOn
    ((Eventually.of_forall fun n =>
      (orbit_continuous (approximation A hA n) _ x).continuousOn).frequently)
  exact (hcont t (by change |t| ≤ |t| + 1; linarith)).continuousAt hN

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowContinuity
