import Mathlib
import RecognitionPhysics.Derivation.Patterns.GrayCycle

/-!
# Visiting the cube

The three-bit walk is bijective and each step, including the return
step, changes one bit. These are statements about a finite walk.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace T7CycleRealization

open Patterns

structure ClosedWalkOnCube (D : ℕ) where
  path : Fin (2 ^ D) → Patterns.Pattern D

def Hamiltonian {D : ℕ} (W : ClosedWalkOnCube D) : Prop :=
  Function.Bijective W.path

def EdgeDistinct {D : ℕ} (W : ClosedWalkOnCube D) : Prop :=
  ∀ i : Fin (2 ^ D), Patterns.OneBitDiff (W.path i) (W.path (i + 1))

theorem edge_distinct_of_grayCycle (D : ℕ) (W : Patterns.GrayCycle D) :
    EdgeDistinct ⟨W.path⟩ :=
  W.oneBit_step

def grayCycle3ClosedWalk : ClosedWalkOnCube 3 where
  path := Patterns.grayCycle3Path

theorem grayCycle3ClosedWalk_hamiltonian :
    Hamiltonian grayCycle3ClosedWalk := by
  simpa [Hamiltonian, grayCycle3ClosedWalk] using Patterns.grayCycle3_bijective

theorem grayCycle3ClosedWalk_edge_distinct :
    EdgeDistinct grayCycle3ClosedWalk := by
  intro i
  simpa [grayCycle3ClosedWalk] using Patterns.grayCycle3_oneBit_step i

end T7CycleRealization
end Foundation
end RecognitionPhysics.Derivation
