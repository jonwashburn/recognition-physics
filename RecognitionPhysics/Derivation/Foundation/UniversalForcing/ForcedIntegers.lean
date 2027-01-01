import RecognitionPhysics.Derivation.Foundation.UniversalForcing.ForcedSemiring

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing
namespace ForcedIntegers

open ArithmeticFromLogic
open ArithmeticFromLogic.LogicNat

def toInt (n : LogicNat) : ℤ := (LogicNat.toNat n : ℤ)

@[simp] theorem toInt_zero : toInt LogicNat.zero = 0 := by simp [toInt]

@[simp] theorem toInt_one : toInt 1 = 1 := by
  show ((LogicNat.toNat 1 : ℕ) : ℤ) = 1
  rw [show LogicNat.toNat 1 = 1 from rfl]
  norm_num

theorem toInt_add (a b : LogicNat) : toInt (a + b) = toInt a + toInt b := by
  simp only [toInt]
  rw [LogicNat.toNat_add]
  push_cast
  ring

theorem toInt_mul (a b : LogicNat) : toInt (a * b) = toInt a * toInt b := by
  simp only [toInt]
  rw [LogicNat.toNat_mul]
  push_cast
  ring

theorem toInt_injective : Function.Injective toInt := by
  intro a b h
  have hnat : LogicNat.toNat a = LogicNat.toNat b := by
    have : (LogicNat.toNat a : ℤ) = (LogicNat.toNat b : ℤ) := h
    exact_mod_cast this
  exact LogicNat.equivNat.injective hnat

theorem toInt_nonneg (n : LogicNat) : 0 ≤ toInt n := by
  simp only [toInt]
  exact Int.natCast_nonneg _

theorem integers_surject (z : ℤ) :
    ∃ a b : LogicNat, z = toInt a - toInt b := by
  refine ⟨LogicNat.fromNat z.toNat, LogicNat.fromNat (-z).toNat, ?_⟩
  simp only [toInt, LogicNat.toNat_fromNat]
  omega

theorem forced_difference_zero_iff (a b : LogicNat) :
    toInt a - toInt b = 0 ↔ a = b := by
  constructor
  · intro h
    have : toInt a = toInt b := by omega
    exact toInt_injective this
  · intro h; subst h; ring

theorem forced_difference_neg_swap (a b : LogicNat) :
    -(toInt a - toInt b) = toInt b - toInt a := by ring

theorem forced_difference_fixed_iff (a b : LogicNat) :
    (toInt a - toInt b = -(toInt a - toInt b)) ↔ a = b := by
  rw [forced_difference_neg_swap]
  constructor
  · intro h
    have hz : toInt a - toInt b = 0 := by omega
    exact (forced_difference_zero_iff a b).mp hz
  · intro h; subst h; ring

structure ForcedIntegersCert where
  embed : LogicNat → ℤ
  embed_zero : embed LogicNat.zero = 0
  embed_one : embed 1 = 1
  embed_add : ∀ a b, embed (a + b) = embed a + embed b
  embed_mul : ∀ a b, embed (a * b) = embed a * embed b
  embed_injective : Function.Injective embed
  differences_surject : ∀ z : ℤ, ∃ a b : LogicNat, z = embed a - embed b
  negation_diagonal : ∀ a b : LogicNat,
      (toInt a - toInt b = -(toInt a - toInt b)) ↔ a = b

def forcedIntegersCert_holds : ForcedIntegersCert where
  embed := toInt
  embed_zero := toInt_zero
  embed_one := toInt_one
  embed_add := toInt_add
  embed_mul := toInt_mul
  embed_injective := toInt_injective
  differences_surject := integers_surject
  negation_diagonal := forced_difference_fixed_iff

end ForcedIntegers
end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
