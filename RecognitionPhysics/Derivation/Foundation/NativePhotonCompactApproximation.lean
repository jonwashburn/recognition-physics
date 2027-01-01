import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveFormGround
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCompactApproximation

open Filter Set
open scoped Topology InnerProductSpace

noncomputable section

section Metric

variable {E : Type*} [MetricSpace E]

theorem totallyBounded_range_of_compact_approximation (u : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∃ v ∈ K, dist (u j) v < ε) :
    TotallyBounded (range u) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨K, hK, N, ha⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 2) (half_pos hε)
  let early : Set E := u '' (↑(Finset.range N) : Set ℕ)
  have hearly : early.Finite := (Finset.finite_toSet _).image u
  refine ⟨t ∪ early, ht.union hearly, ?_⟩
  rintro x ⟨j, rfl⟩
  by_cases hj : j < N
  · have hu : u j ∈ early := ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact Set.mem_iUnion.mpr ⟨u j, Set.mem_iUnion.mpr
      ⟨Or.inr hu, by simpa only [Metric.mem_ball, dist_self] using hε⟩⟩
  · obtain ⟨v, hv, huv⟩ := ha j (Nat.le_of_not_gt hj)
    obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (hcover hv)
    have hdist : dist (u j) w < ε := by
      calc
        dist (u j) w ≤ dist (u j) v + dist v w := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add huv (Metric.mem_ball.mp hvw)
        _ = ε := add_halves ε
    exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr
      ⟨Or.inl hw, Metric.mem_ball.mpr hdist⟩⟩

theorem exists_strong_subsequence_of_compact_approximation [CompleteSpace E]
    (u : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∃ v ∈ K, dist (u j) v < ε) :
    ∃ x : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (u ∘ σ) atTop (𝓝 x) := by
  have hc : IsCompact (closure (range u)) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_range_of_compact_approximation u h).closure,
        isClosed_closure.isComplete⟩
  obtain ⟨x, _, σ, hσ, ht⟩ := hc.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  exact ⟨x, σ, hσ, ht⟩

end Metric

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E]

def FiniteDimensionalApproximation (u : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Submodule ℂ E, FiniteDimensional ℂ K ∧
    ∃ R : ℝ, ∃ N : ℕ, ∀ j, N ≤ j →
      ∃ v : K, ‖v‖ ≤ R ∧ dist (u j) (v : E) < ε

theorem finiteDimensionalApproximation_compact (u : ℕ → E)
    (h : FiniteDimensionalApproximation u) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∃ N : ℕ, ∀ j, N ≤ j → ∃ v ∈ K, dist (u j) v < ε := by
  intro ε hε
  obtain ⟨K, hK, R, N, ha⟩ := h ε hε
  letI : FiniteDimensional ℂ K := hK
  letI : ProperSpace K := FiniteDimensional.proper ℂ K
  refine ⟨Subtype.val '' Metric.closedBall (0 : K) R,
    (isCompact_closedBall (0 : K) R).image continuous_subtype_val, N, ?_⟩
  intro j hj
  obtain ⟨v, hv, hd⟩ := ha j hj
  refine ⟨(v : E), ⟨v, ?_, rfl⟩, hd⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hv

theorem exists_normalized_strong_subsequence
    (u : ℕ → E) (hunit : ∀ j, ‖u j‖ = 1)
    (h : FiniteDimensionalApproximation u) :
    ∃ x : E, ‖x‖ = 1 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (u ∘ σ) atTop (𝓝 x) := by
  obtain ⟨x, σ, hσ, ht⟩ :=
    exists_strong_subsequence_of_compact_approximation u
      (finiteDimensionalApproximation_compact u h)
  have hn : ‖x‖ = 1 := by
    have htNorm := ht.norm
    simp only [Function.comp_apply, hunit] at htNorm
    exact tendsto_nhds_unique htNorm tendsto_const_nhds
  exact ⟨x, hn, σ, hσ, ht⟩

theorem exists_normalized_ground_of_compact_approximation
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (e : ℝ)
    (hFloor : ∀ v : A.domain,
      0 ≤ (inner ℂ (v : E) (A v - (e : ℂ) • (v : E))).re)
    (u : ℕ → A.domain) (hunit : ∀ j, ‖(u j : E)‖ = 1)
    (hApprox : FiniteDimensionalApproximation (fun j => (u j : E)))
    (hEnergy : Tendsto (fun j => (inner ℂ (u j : E)
      (A (u j) - (e : ℂ) • (u j : E))).re) atTop (𝓝 0)) :
    ∃ x : E, ‖x‖ = 1 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (e : ℂ) • x := by
  obtain ⟨x, hn, σ, hσ, ht⟩ :=
    exists_normalized_strong_subsequence (fun j => (u j : E)) hunit hApprox
  have hWeak : NativePhotonWeakGround.WeakInnerTendsto atTop
      (fun j => (u (σ j) : E)) x := by
    intro v
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).inner
      (𝕜 := ℂ) ht
  obtain ⟨hx, hval⟩ := NativePhotonPositiveFormGround.weak_minimizing_eigenvector
    A hA e hFloor (fun j => u (σ j)) x hWeak (hEnergy.comp hσ.tendsto_atTop)
  exact ⟨x, hn, hx, hval⟩

end Hilbert
end

end RecognitionPhysics.Derivation.Foundation.NativePhotonCompactApproximation
