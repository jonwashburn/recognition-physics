import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

inductive Primitive where

  | distinction

  | lawOfLogic
  deriving DecidableEq, Repr

structure RealityClaim (R : Type u) where
  label : String
  holds : R -> Prop

def Forced {R : Type u} (Admissible : Set R) (C : RealityClaim R) : Prop :=
  ∀ R0 : R, R0 ∈ Admissible -> C.holds R0

def Independent {R : Type u} (Admissible : Set R) (C : RealityClaim R) : Prop :=
  ∃ R0 R1 : R,
    R0 ∈ Admissible ∧ R1 ∈ Admissible ∧ C.holds R0 ∧ ¬ C.holds R1

structure SelectionPrinciple {R : Type u} (Admissible : Set R)
    (C : RealityClaim R) where
  label : String
  applies : Prop

def Selected {R : Type u} (Admissible : Set R) (C : RealityClaim R) : Prop :=
  ¬ Forced Admissible C ∧ Nonempty (SelectionPrinciple Admissible C)

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
