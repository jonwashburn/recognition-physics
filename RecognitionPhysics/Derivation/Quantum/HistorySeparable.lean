import RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
import Mathlib.Topology.Algebra.Module.Basic

namespace RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

noncomputable section
open TopologicalSpace

theorem lp2_separable {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, SeparableSpace (E i)] : SeparableSpace (lp E 2) := by
  classical
  let S : Set (lp E 2) := ⋃ i, Set.range (lp.singleContinuousLinearMap ℂ E 2 i)
  have hs : IsSeparable S := .iUnion fun i =>
    isSeparable_range (lp.singleContinuousLinearMap ℂ E 2 i).continuous
  have hd : Dense (Submodule.span ℂ S : Set (lp E 2)) := by
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
      (Filter.Eventually.of_forall fun s => ?_)
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨i, ⟨x i, rfl⟩⟩
  exact hd.isSeparable_iff.mp hs.span

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  [∀ n, SeparableSpace (H n)] (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1))

instance innovationSeparable (n : ℕ) : SeparableSpace (Innovation H V n) := by
  cases n <;> dsimp [Innovation] <;> infer_instance

theorem carrier_separable : SeparableSpace (Carrier H V) :=
  lp2_separable (Innovation H V)

end
end RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
