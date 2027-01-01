import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Patterns
import RecognitionPhysics.Derivation.Cost

/-!
# A counting condition for a cycle

Covering every three-bit pattern requires at least eight positions.
The assumption supplies a surjection. This argument concerns the
length of the list and makes no assertion about adjacency.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace SimplicialLedger

open Constants Patterns Cost

structure Simplex3 where
  vertices : Fin 4 → (Fin 3 → ℝ)
  volume   : ℝ
  vol_pos  : volume > 0

structure SimplicialLedger where
  simplices : Set Simplex3

  non_empty : simplices.Nonempty

structure SimplicialSheaf (L : SimplicialLedger) where
  potential : Simplex3 → ℝ

noncomputable def local_J_cost (s : Simplex3) (psi : ℝ) : ℝ :=
  Jcost psi * s.volume

noncomputable def global_J_cost (L : SimplicialLedger) (S : SimplicialSheaf L) [Fintype L.simplices] : ℝ :=
  ∑ s : L.simplices, local_J_cost s (S.potential s)

def coversThreeBits (cycle : List Simplex3) : Prop :=
  cycle ≠ [] ∧

  ∃ pass : Fin cycle.length → Pattern 3, Function.Surjective pass

theorem cover_has_surjection {cycle : List Simplex3}
    (hloop : coversThreeBits cycle) :
    ∃ pass : Fin cycle.length → Pattern 3, Function.Surjective pass := by
  exact hloop.2

theorem cycle_length_ge_eight (_L : SimplicialLedger) :
    ∀ cycle : List Simplex3,
    (coversThreeBits cycle) → 8 ≤ cycle.length := by
  intro cycle hloop
  rcases cover_has_surjection hloop with ⟨pass, hsurj⟩
  exact eight_tick_min pass hsurj

end SimplicialLedger
end Foundation
end RecognitionPhysics.Derivation
