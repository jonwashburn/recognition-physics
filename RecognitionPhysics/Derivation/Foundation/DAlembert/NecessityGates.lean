import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.DAlembert.Counterexamples

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace NecessityGates

open Real
open RecognitionPhysics.Derivation.Cost
open RecognitionPhysics.Derivation.Foundation.DAlembert.Counterexamples

def HasInteraction (F : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    F (x * y) + F (x / y) ≠ 2 * F x + 2 * F y

lemma Fquad_additive (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Fquad (x * y) + Fquad (x / y) = 2 * Fquad x + 2 * Fquad y := by

  simpa [Padd] using (Fquad_consistency x y hx hy)

theorem Fquad_noInteraction : ¬ HasInteraction Fquad := by
  intro h
  rcases h with ⟨x, y, hx, hy, hneq⟩
  exact hneq (Fquad_additive x y hx hy)

theorem Jcost_hasInteraction : HasInteraction Jcost := by

  refine ⟨2, 2, by norm_num, by norm_num, ?_⟩

  norm_num [Jcost]

end NecessityGates
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
