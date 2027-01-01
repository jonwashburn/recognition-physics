import RecognitionPhysics.Derivation.Foundation.UniversalForcing.CanonicalForcing

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing
namespace ForcedSemiring

open ArithmeticFromLogic
open ArithmeticFromLogic.LogicNat

theorem map_preserves_add (h : LogicNat → LogicNat)
    (h0 : h LogicNat.zero = LogicNat.zero)
    (hs : ∀ n, h (LogicNat.succ n) = LogicNat.succ (h n)) :
    ∀ a b : LogicNat, h (a + b) = h a + h b := by
  intro a b
  induction b with
  | identity =>
      show h (a + LogicNat.zero) = h a + h LogicNat.zero
      rw [add_zero, h0, add_zero]
  | step b ih =>
      show h (a + LogicNat.succ b) = h a + h (LogicNat.succ b)
      rw [add_succ, hs, ih, hs, add_succ]

theorem map_preserves_mul (h : LogicNat → LogicNat)
    (h0 : h LogicNat.zero = LogicNat.zero)
    (hs : ∀ n, h (LogicNat.succ n) = LogicNat.succ (h n)) :
    ∀ a b : LogicNat, h (a * b) = h a * h b := by
  have hadd := map_preserves_add h h0 hs
  intro a b
  induction b with
  | identity =>
      show h (a * LogicNat.zero) = h a * h LogicNat.zero
      rw [mul_zero, h0, mul_zero]
  | step b ih =>
      show h (a * LogicNat.succ b) = h a * h (LogicNat.succ b)
      rw [mul_succ, hadd, ih, hs, mul_succ]

theorem map_preserves_one (h : LogicNat → LogicNat)
    (h0 : h LogicNat.zero = LogicNat.zero)
    (hs : ∀ n, h (LogicNat.succ n) = LogicNat.succ (h n)) :
    h 1 = 1 := by
  show h (LogicNat.succ LogicNat.zero) = LogicNat.succ LogicNat.zero
  rw [hs, h0]

noncomputable def forcingFn (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) :
    LogicNat → LogicNat :=
  fun n => (UniversalForcing.Strict.StrictLogicRealization.universal_forcing.{0,0,0,0,0,0} R S) n

theorem forcingFn_zero (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) :
    forcingFn R S LogicNat.zero = LogicNat.zero :=
  UniversalForcing.Strict.StrictLogicRealization.universal_forcing_map_zero R S

theorem forcingFn_succ (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) (n : LogicNat) :
    forcingFn R S (LogicNat.succ n) = LogicNat.succ (forcingFn R S n) :=
  UniversalForcing.Strict.StrictLogicRealization.universal_forcing_map_step R S n

theorem forcingFn_add (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0})
    (a b : LogicNat) :
    forcingFn R S (a + b) = forcingFn R S a + forcingFn R S b :=
  map_preserves_add (forcingFn R S) (forcingFn_zero R S) (forcingFn_succ R S) a b

theorem forcingFn_mul (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0})
    (a b : LogicNat) :
    forcingFn R S (a * b) = forcingFn R S a * forcingFn R S b :=
  map_preserves_mul (forcingFn R S) (forcingFn_zero R S) (forcingFn_succ R S) a b

theorem forcingFn_one (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) :
    forcingFn R S 1 = 1 :=
  map_preserves_one (forcingFn R S) (forcingFn_zero R S) (forcingFn_succ R S)

theorem forcingFn_bijective (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) :
    Function.Bijective (forcingFn R S) :=
  (UniversalForcing.Strict.StrictLogicRealization.universal_forcing.{0,0,0,0,0,0} R S).bijective

theorem forcingFn_unique (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0})
    (f : LogicNat → LogicNat)
    (h0 : f LogicNat.zero = LogicNat.zero)
    (hs : ∀ n, f (LogicNat.succ n) = LogicNat.succ (f n)) :
    f = forcingFn R S :=
  UniversalForcing.Strict.StrictLogicRealization.universal_forcing_unique R S f h0 hs

structure ForcedSemiringCert where
  map : ∀ (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}), LogicNat → LogicNat
  bij : ∀ R S, Function.Bijective (map R S)
  zero : ∀ R S, map R S LogicNat.zero = LogicNat.zero
  one : ∀ R S, map R S 1 = 1
  add : ∀ R S a b, map R S (a + b) = map R S a + map R S b
  mul : ∀ R S a b, map R S (a * b) = map R S a * map R S b
  unique : ∀ R S (f : LogicNat → LogicNat),
      f LogicNat.zero = LogicNat.zero →
      (∀ n, f (LogicNat.succ n) = LogicNat.succ (f n)) →
      f = map R S

noncomputable def forcedSemiringCert_holds : ForcedSemiringCert where
  map := forcingFn
  bij := forcingFn_bijective
  zero := forcingFn_zero
  one := forcingFn_one
  add := forcingFn_add
  mul := forcingFn_mul
  unique := forcingFn_unique

theorem forcingFn_eq_id (R S : UniversalForcing.Strict.StrictLogicRealization.{0,0}) :
    forcingFn R S = id :=
  (forcingFn_unique R S id rfl (fun _ => rfl)).symm

theorem toNat_one : LogicNat.toNat 1 = 1 := rfl

structure ForcedArithmeticIsNat where
  toEquiv : LogicNat ≃ Nat
  map_zero : toEquiv LogicNat.zero = 0
  map_one : toEquiv 1 = 1
  map_add : ∀ a b, toEquiv (a + b) = toEquiv a + toEquiv b
  map_mul : ∀ a b, toEquiv (a * b) = toEquiv a * toEquiv b

noncomputable def forcedArithmeticIsNat : ForcedArithmeticIsNat where
  toEquiv := LogicNat.equivNat
  map_zero := LogicNat.toNat_zero
  map_one := toNat_one
  map_add := LogicNat.toNat_add
  map_mul := LogicNat.toNat_mul

end ForcedSemiring
end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
