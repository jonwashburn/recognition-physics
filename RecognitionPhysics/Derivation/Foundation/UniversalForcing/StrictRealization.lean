import RecognitionPhysics.Derivation.Foundation.UniversalForcing

/-!
# Free iteration and its interpretation

The orbit of formal steps is built before interpreting it in the
specified carrier. Repetition in the carrier need not identify
the corresponding formal steps.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing
namespace Strict

open ArithmeticFromLogic

universe u v

structure StrictLogicRealization where
  Carrier : Type u
  Cost : Type v
  zeroCost : Zero Cost
  compare : Carrier → Carrier → Cost
  compose : Carrier → Carrier → Carrier
  one : Carrier
  generator : Carrier
  identity_law : ∀ x : Carrier, compare x x = 0
  non_contradiction_law : ∀ x y : Carrier, compare x y = compare y x

  nontrivial_law : compare generator one ≠ 0

attribute [instance] StrictLogicRealization.zeroCost

namespace StrictLogicRealization

abbrev FreeOrbit (_R : StrictLogicRealization) : Type :=
  LogicNat

def interpret (R : StrictLogicRealization) : FreeOrbit R → R.Carrier
  | LogicNat.identity => R.one
  | LogicNat.step n => R.compose R.generator (interpret R n)

@[simp] theorem interpret_zero (R : StrictLogicRealization) :
    interpret R LogicNat.zero = R.one := rfl

@[simp] theorem interpret_step (R : StrictLogicRealization) (n : FreeOrbit R) :
    interpret R (LogicNat.succ n) = R.compose R.generator (interpret R n) := rfl

def toLightweight (R : StrictLogicRealization) : LogicRealization where
  Carrier := R.Carrier
  Cost := R.Cost
  zeroCost := R.zeroCost
  compare := R.compare
  zero := R.one
  step := fun x => R.compose R.generator x
  Orbit := FreeOrbit R
  orbitZero := LogicNat.zero
  orbitStep := LogicNat.succ
  interpret := interpret R
  interpret_zero := rfl
  interpret_step := by intro n; rfl
  orbit_no_confusion := by
    intro n h
    exact LogicNat.zero_ne_succ n h
  orbit_step_injective := LogicNat.succ_injective
  orbit_induction := by
    intro P h0 hs n
    exact LogicNat.induction (motive := P) h0 hs n
  orbitEquivLogicNat := Equiv.refl LogicNat
  orbitEquiv_zero := rfl
  orbitEquiv_step := by intro n; rfl
  identity := R.identity_law
  nonContradiction := R.non_contradiction_law

  nontrivial := ⟨R.generator, R.nontrivial_law⟩

def arith (R : StrictLogicRealization) : ArithmeticOf (toLightweight R) :=
  arithmeticOf (toLightweight R)

def arith_equiv_logicNat (R : StrictLogicRealization) :
    (arith R).peano.carrier ≃ LogicNat :=
  (toLightweight R).orbitEquivLogicNat

noncomputable def universal_forcing (R S : StrictLogicRealization) :
    (arith R).peano.carrier ≃ (arith S).peano.carrier :=
  ArithmeticOf.equivOfInitial (arith R) (arith S)

theorem peano_surface (R : StrictLogicRealization) :
    ArithmeticOf.PeanoSurface (arith R) :=
  UniversalForcing.peano_surface (toLightweight R)

end StrictLogicRealization

end Strict
end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
