import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointRegularization

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointStrongApprox

open Filter RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem normalized_approximation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (r : ℝ) (hr : r ≠ 0), R ≤ |r| →
      ‖normalized A hA r hr x - x‖ < ε := by
  obtain ⟨y, hy, hxy⟩ := hA.dense_domain.exists_dist_lt x (by positivity : 0 < ε / 4)
  let v : A.domain := ⟨y, hy⟩
  let R : ℝ := ‖A v‖ / (ε / 2) + 1
  refine ⟨R, by dsimp [R]; positivity, ?_⟩
  intro r hr hR
  have hhalf : 0 < ε / 2 := by positivity
  have hi : ‖A v‖ / (ε / 2) < |r| := lt_of_lt_of_le (by dsimp [R]; linarith) hR
  have hsmall : |r|⁻¹ * ‖A v‖ < ε / 2 := by
    rw [inv_mul_eq_div]
    apply (div_lt_iff₀ (abs_pos.mpr hr)).mpr
    have hh := (div_lt_iff₀ hhalf).mp hi
    linarith
  have hbound := normalized_error_near_domain A hA r hr x v
  change dist x (v : E) < ε / 4 at hxy
  rw [dist_eq_norm] at hxy
  linarith

theorem normalized_tendsto {ι : Type*} {l : Filter ι}
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (hlim : Tendsto (fun i => |r i|) l atTop) (x : E) :
    Tendsto (fun i => normalized A hA (r i) (hr i) x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := normalized_approximation A hA x ε hε
  filter_upwards [(tendsto_atTop.1 hlim) R] with i hi
  simpa only [dist_eq_norm] using hR (r i) (hr i) hi

theorem regularized_tendsto {ι : Type*} {l : Filter ι}
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (hlim : Tendsto (fun i => |r i|) l atTop) (x : A.domain) :
    Tendsto (fun i => regularized A hA (r i) (hr i) (x : E)) l (𝓝 (A x)) := by
  have hp := normalized_tendsto A hA r hr hlim (A x)
  have hm := normalized_tendsto A hA (fun i => -r i) (fun i => neg_ne_zero.mpr (hr i))
    (by simpa only [abs_neg] using hlim) (A x)
  have ht := (hp.add hm).const_smul (((1 / 2 : ℝ) : ℂ))
  have hc : ((1 / 2 : ℝ) : ℂ) • (A x + A x) = A x := by
    push_cast
    module
  simpa only [hc, ← regularized_on_domain] using ht

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointStrongApprox
