import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.SimplicialLedger
import RecognitionPhysics.Derivation.Foundation.SimplicialLedger.DirichletAction

/-!
# Zero field on a weighted graph

The discrete Laplacian vanishes at the zero field. The second
identity gives the cost at unit ratio. The two statements use the
definitions on the graph, without any continuum limit.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace SimplicialLedger
namespace ContinuumBridge

open Constants Cost

noncomputable section

theorem zero_field_laplacian {n : ℕ} (G : WeightedLedgerGraph n) :
    ∀ i, discrete_laplacian G (fun _ => (0 : ℝ)) i = 0 := by
  intro i
  unfold discrete_laplacian
  simp only [sub_self, mul_zero]
  exact Finset.sum_const_zero

theorem flat_zero_cost : Jcost 1 = 0 := Jcost_unit0

end

end ContinuumBridge
end SimplicialLedger
end Foundation
end RecognitionPhysics.Derivation
