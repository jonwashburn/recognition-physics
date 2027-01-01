import Mathlib

/-!
# Ordering the labels

The order in this file is defined by the listed ranks. Facts about
these five labels do not establish relative consistency or independence
of the corresponding logical theories.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

inductive StrengthTag where

  | deltaOnly

  | traceClosure

  | choice

  | powerComprehension

  | classicalExtension
  deriving DecidableEq, Repr

structure StrengthClaim where
  label : String
  tag : StrengthTag
  statement : String
  deriving Repr

def StrengthTag.rank : StrengthTag → ℕ
  | deltaOnly => 0
  | traceClosure => 1
  | choice => 2
  | powerComprehension => 3
  | classicalExtension => 4

def StrengthTag.le (a b : StrengthTag) : Prop := a.rank ≤ b.rank

def StrengthTag.lt (a b : StrengthTag) : Prop := a.rank < b.rank

instance : LE StrengthTag := ⟨StrengthTag.le⟩
instance : LT StrengthTag := ⟨StrengthTag.lt⟩

instance (a b : StrengthTag) : Decidable (a ≤ b) :=
  decidable_of_iff (a.rank ≤ b.rank) Iff.rfl

instance (a b : StrengthTag) : Decidable (a < b) :=
  decidable_of_iff (a.rank < b.rank) Iff.rfl

theorem StrengthTag.rank_injective : Function.Injective StrengthTag.rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [StrengthTag.rank]

theorem StrengthTag.strict_chain :
    StrengthTag.deltaOnly < StrengthTag.traceClosure ∧
    StrengthTag.traceClosure < StrengthTag.choice ∧
    StrengthTag.choice < StrengthTag.powerComprehension ∧
    StrengthTag.powerComprehension < StrengthTag.classicalExtension := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem StrengthTag.deltaOnly_lt_traceClosure :
    StrengthTag.deltaOnly < StrengthTag.traceClosure := by
  decide

theorem deltaOnly_ne_traceClosure :
    StrengthTag.deltaOnly ≠ StrengthTag.traceClosure := by
  decide

theorem choice_ne_deltaOnly :
    StrengthTag.choice ≠ StrengthTag.deltaOnly := by
  decide

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
