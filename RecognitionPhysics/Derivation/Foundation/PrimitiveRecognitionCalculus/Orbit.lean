import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Basic

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

inductive DistinctionNat where
  | zero
  | succ : DistinctionNat → DistinctionNat
  deriving DecidableEq, Repr

namespace DistinctionNat

theorem zero_ne_succ (n : DistinctionNat) :
    zero ≠ succ n := by
  intro h
  cases h

theorem succ_injective :
    Function.Injective succ := by
  intro a b h
  cases h
  rfl

theorem induction {P : DistinctionNat → Prop}
    (hzero : P zero)
    (hsucc : ∀ n : DistinctionNat, P n → P (succ n)) :
    ∀ n : DistinctionNat, P n := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => exact hsucc n ih

def toNat : DistinctionNat → Nat
  | zero => 0
  | succ n => Nat.succ (toNat n)

def ofNat : Nat → DistinctionNat
  | 0 => zero
  | Nat.succ n => succ (ofNat n)

@[simp] theorem toNat_zero :
    toNat zero = 0 := by
  rfl

@[simp] theorem toNat_succ (n : DistinctionNat) :
    toNat (succ n) = Nat.succ (toNat n) := by
  rfl

@[simp] theorem ofNat_zero :
    ofNat 0 = zero := by
  rfl

@[simp] theorem ofNat_succ (n : Nat) :
    ofNat (Nat.succ n) = succ (ofNat n) := by
  rfl

theorem toNat_ofNat (n : Nat) :
    toNat (ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [ofNat, ih]

theorem ofNat_toNat (n : DistinctionNat) :
    ofNat (toNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [toNat, ih]

def equivNat : DistinctionNat ≃ Nat where
  toFun := toNat
  invFun := ofNat
  left_inv := ofNat_toNat
  right_inv := toNat_ofNat

end DistinctionNat

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
