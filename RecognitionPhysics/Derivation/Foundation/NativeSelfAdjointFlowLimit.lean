import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointCommutation
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointStrongApprox
import RecognitionPhysics.Derivation.Foundation.NativeBoundedFlowComparison
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLimit

open Filter RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointCommutation NativeSelfAdjointStrongApprox
open NativeBoundedHamiltonianFlow NativeBoundedFlowComparison
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def scale (n : ℕ) : ℝ := (n + 1 : ℕ)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_tendsto : Tendsto (fun n => |scale n|) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [abs_of_pos (scale_pos n)]
  have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp [scale]
  push_cast
  linarith

def approximation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (n : ℕ) : E →L[ℂ] E :=
  regularized A hA (scale n) (ne_of_gt (scale_pos n))

def approximateFlow (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (n : ℕ) (t : ℝ) :
    E ≃ₗᵢ[ℂ] E :=
  unitaryEvolution (approximation A hA n)
    (regularized_isSelfAdjoint A hA (scale n) (ne_of_gt (scale_pos n))) t

theorem approximation_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : A.domain) :
    Tendsto (fun n => approximation A hA n (x : E)) atTop (𝓝 (A x)) :=
  regularized_tendsto A hA scale (fun n => ne_of_gt (scale_pos n)) scale_tendsto x

theorem approximateFlow_comparison (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (m n : ℕ) (t : ℝ) (x : E) :
    dist (approximateFlow A hA m t x) (approximateFlow A hA n t x) ≤
      |t| * dist (approximation A hA m x) (approximation A hA n x) := by
  simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply] using
    comparison_bound (approximation A hA m) (approximation A hA n)
      (regularized_isSelfAdjoint A hA _ _) (regularized_isSelfAdjoint A hA _ _)
      (regularized_commute A hA _ _ _ _) t x

theorem approximateFlow_cauchy_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) : CauchySeq (fun n => approximateFlow A hA n t (x : E)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  have hδ : 0 < ε / (|t| + 1) := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (approximation_tendsto A hA x).cauchySeq
    (ε / (|t| + 1)) hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  have hd := hN m hm n hn
  have ht := approximateFlow_comparison A hA m n t (x : E)
  have hh := (mul_lt_mul_of_pos_right hd (by positivity : 0 < |t| + 1))
  rw [div_mul_cancel₀ _ (by positivity : |t| + 1 ≠ 0)] at hh
  nlinarith [show 0 ≤ dist (approximation A hA m (x : E))
    (approximation A hA n (x : E)) from dist_nonneg]

theorem approximateFlow_cauchy (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : E) : CauchySeq (fun n => approximateFlow A hA n t x) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hA.dense_domain.exists_dist_lt x (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1
    (approximateFlow_cauchy_domain A hA t ⟨y, hy⟩) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hd := hN m hm n hn
  have he : dist (approximateFlow A hA m t x) (approximateFlow A hA n t x) ≤
      dist x y + dist (approximateFlow A hA m t y) (approximateFlow A hA n t y) +
        dist y x := by
    calc
      _ ≤ dist (approximateFlow A hA m t x) (approximateFlow A hA m t y) +
          dist (approximateFlow A hA m t y) (approximateFlow A hA n t x) := dist_triangle _ _ _
      _ ≤ dist x y + (dist (approximateFlow A hA m t y) (approximateFlow A hA n t y) +
          dist y x) := by
        rw [(approximateFlow A hA m t).isometry.dist_eq]
        exact add_le_add le_rfl (by
          simpa only [(approximateFlow A hA n t).isometry.dist_eq] using
            dist_triangle (approximateFlow A hA m t y) (approximateFlow A hA n t y)
              (approximateFlow A hA n t x))
      _ = _ := by ring
  rw [dist_comm y x] at he
  linarith

def limitFlow (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (x : E) : E :=
  Classical.choose (cauchySeq_tendsto_of_complete (approximateFlow_cauchy A hA t x))

theorem approximateFlow_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : E) :
    Tendsto (fun n => approximateFlow A hA n t x) atTop (𝓝 (limitFlow A hA t x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (approximateFlow_cauchy A hA t x))

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLimit
