import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Strength

/-!
# Distinctions and traces

The constructions begin with the indicated alternatives and finite
traces. The orbit construction supplies an explicit comparison with
the natural numbers in the ambient type theory.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

inductive DistinctionAct where
  | delta
  deriving DecidableEq, Repr

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

structure Endpoint where
  side : Side
  deriving DecidableEq, Repr

def Endpoint.left : Endpoint :=
  ⟨Side.left⟩

def Endpoint.right : Endpoint :=
  ⟨Side.right⟩

inductive Trace where
  | empty
  | extend : Trace → DistinctionAct → Trace
  deriving DecidableEq, Repr

namespace Trace

def step (T : Trace) : Trace :=
  Trace.extend T DistinctionAct.delta

def append : Trace → Trace → Trace
  | T, Trace.empty => T
  | T, Trace.extend U a => Trace.extend (append T U) a

@[simp] theorem append_empty (T : Trace) :
    append T Trace.empty = T := by
  rfl

@[simp] theorem append_extend (T U : Trace) (a : DistinctionAct) :
    append T (Trace.extend U a) = Trace.extend (append T U) a := by
  rfl

@[simp] theorem empty_append (T : Trace) :
    append Trace.empty T = T := by
  induction T with
  | empty => rfl
  | extend T a ih =>
      simp [append, ih]

theorem append_assoc (T U V : Trace) :
    append (append T U) V = append T (append U V) := by
  induction V with
  | empty => rfl
  | extend V a ih =>
      simp [append, ih]

def Extends (T U : Trace) : Prop :=
  ∃ V : Trace, append T V = U

theorem extends_refl (T : Trace) :
    Extends T T := by
  exact ⟨Trace.empty, rfl⟩

theorem extends_trans {T U V : Trace}
    (hTU : Extends T U) (hUV : Extends U V) :
    Extends T V := by
  rcases hTU with ⟨A, hA⟩
  rcases hUV with ⟨B, hB⟩
  refine ⟨append A B, ?_⟩
  rw [← append_assoc, hA, hB]

def orbitTrace : Nat → Trace
  | 0 => Trace.empty
  | Nat.succ n => step (orbitTrace n)

def length : Trace → Nat
  | Trace.empty => 0
  | Trace.extend T _ => Nat.succ (length T)

@[simp] theorem length_empty :
    length Trace.empty = 0 := by
  rfl

@[simp] theorem length_extend (T : Trace) (a : DistinctionAct) :
    length (Trace.extend T a) = Nat.succ (length T) := by
  rfl

theorem length_orbitTrace (n : Nat) :
    length (orbitTrace n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [orbitTrace, step, ih]

end Trace

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
