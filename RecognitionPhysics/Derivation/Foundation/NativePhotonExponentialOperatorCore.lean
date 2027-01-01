import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEnergyDensity

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialOperatorCore

open Filter LinearPMap NativePhotonPhysicalField NativePhotonGraphCore
open NativePhotonExponentialEnergyDensity
open scoped Topology

theorem graphPoint_mem_exponentialGraph_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    graphPoint hCE ψ ∈ (exponentialGraph hCE).topologicalClosure := by
  apply (exponentialGraph hCE).isClosed_topologicalClosure.mem_of_tendsto
    (truncate_graph_tendsto (energy hCE) ψ)
  exact Eventually.of_forall fun R =>
    truncate_graph_mem_closure hCE (homogeneousGraphApproximation hCE) R (ψ : Carrier)

theorem exponentialGraph_topologicalClosure {CE : ℝ} (hCE : 0 ≤ CE) :
    (exponentialGraph hCE).topologicalClosure = (freeEnergy hCE).graph := by
  apply le_antisymm
  · exact (exponentialGraph hCE).topologicalClosure_minimal
      inf_le_left (freeEnergy_isClosed hCE)
  · intro p hp
    obtain ⟨ψ, rfl⟩ := (LinearPMap.mem_graph_iff' (freeEnergy hCE)).mp hp
    exact graphPoint_mem_exponentialGraph_closure hCE ψ

end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialOperatorCore
end
