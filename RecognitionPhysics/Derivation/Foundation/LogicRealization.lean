import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation
import RecognitionPhysics.Derivation.Foundation.ArithmeticFromLogic

/-!
# Arithmetic carried by a successor orbit

The lightweight structure supplies an equivalence between the orbit
and the given natural number object, compatible with zero and step.
The interpretation in the carrier need not be injective. Faithfulness
requires separate hypotheses.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation

open LogicAsFunctionalEquation
open ArithmeticFromLogic

universe u v

structure LogicRealization where
  Carrier : Type u
  Cost : Type v
  zeroCost : Zero Cost
  compare : Carrier → Carrier → Cost
  zero : Carrier
  step : Carrier → Carrier
  Orbit : Type u
  orbitZero : Orbit
  orbitStep : Orbit → Orbit
  interpret : Orbit → Carrier
  interpret_zero : interpret orbitZero = zero
  interpret_step : ∀ n : Orbit, interpret (orbitStep n) = step (interpret n)
  orbit_no_confusion : ∀ n : Orbit, orbitZero ≠ orbitStep n
  orbit_step_injective : Function.Injective orbitStep
  orbit_induction :
    ∀ P : Orbit → Prop,
      P orbitZero →
      (∀ n, P n → P (orbitStep n)) →
      ∀ n, P n
  orbitEquivLogicNat : Orbit ≃ LogicNat
  orbitEquiv_zero : orbitEquivLogicNat orbitZero = LogicNat.zero
  orbitEquiv_step : ∀ n : Orbit,
    orbitEquivLogicNat (orbitStep n) = LogicNat.succ (orbitEquivLogicNat n)
  identity : ∀ x : Carrier, compare x x = 0
  nonContradiction : ∀ x y : Carrier, compare x y = compare y x

  nontrivial : ∃ x : Carrier, compare x zero ≠ 0

attribute [instance] LogicRealization.zeroCost

namespace LogicRealization

def hasIdentityStep (R : LogicRealization) : Prop :=
  ∃ x : R.Carrier, R.compare x R.zero ≠ 0

theorem hasIdentityStep_of_nontrivial (R : LogicRealization) :
    R.hasIdentityStep :=
  R.nontrivial

structure FaithfulArithmeticInterpretation (R : LogicRealization) : Prop where
  injective : Function.Injective R.interpret
  zero_step_noncollapse : ∀ n : R.Orbit, R.interpret R.orbitZero ≠ R.interpret (R.orbitStep n)

noncomputable def positiveRatioOrbitInterpret
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    LogicNat → {x : ℝ // 0 < x}
  | LogicNat.identity => ⟨1, one_pos⟩
  | LogicNat.step n =>
      let γ : ℝ := Classical.choose h.non_trivial
      let x := positiveRatioOrbitInterpret C h n
      ⟨γ * x.1, mul_pos (Classical.choose_spec h.non_trivial).1 x.2⟩

@[simp] theorem positiveRatioOrbitInterpret_val
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) (n : LogicNat) :
    (positiveRatioOrbitInterpret C h n).1 =
      ArithmeticFromLogic.embed (ArithmeticFromLogic.generatorOfLawsOfLogic h) n := by
  induction n with
  | identity =>
      rfl
  | step n ih =>
      simp [positiveRatioOrbitInterpret, ArithmeticFromLogic.embed, ih,
        ArithmeticFromLogic.generatorOfLawsOfLogic]

noncomputable def ofPositiveRatioComparison
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    LogicRealization where
  Carrier := {x : ℝ // 0 < x}
  Cost := ℝ
  zeroCost := inferInstance
  compare := fun x y => C x.1 y.1
  zero := ⟨1, one_pos⟩
  step := fun x =>
    let γ : ℝ := Classical.choose h.non_trivial
    ⟨γ * x.1, mul_pos (Classical.choose_spec h.non_trivial).1 x.2⟩
  Orbit := LogicNat
  orbitZero := LogicNat.zero
  orbitStep := LogicNat.succ
  interpret := positiveRatioOrbitInterpret C h
  interpret_zero := rfl
  interpret_step := by
    intro n
    rfl
  orbit_no_confusion := by
    intro n hzero
    exact LogicNat.zero_ne_succ n hzero
  orbit_step_injective := LogicNat.succ_injective
  orbit_induction := by
    intro P h0 hs n
    exact LogicNat.induction (motive := P) h0 hs n
  orbitEquivLogicNat := Equiv.refl LogicNat
  orbitEquiv_zero := rfl
  orbitEquiv_step := by intro n; rfl
  identity := by
    intro x
    exact h.identity x.1 x.2
  nonContradiction := by
    intro x y
    exact h.non_contradiction x.1 y.1 x.2 y.2

  nontrivial := by
    rcases h.non_trivial with ⟨x, hx, hcost⟩
    exact ⟨⟨x, hx⟩, hcost⟩

theorem positiveRatio_hasIdentityStep
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    (ofPositiveRatioComparison C h).hasIdentityStep :=
  hasIdentityStep_of_nontrivial _

theorem positiveRatio_interpret_injective
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    Function.Injective (positiveRatioOrbitInterpret C h) := by
  intro a b hab
  have hval := congrArg Subtype.val hab
  rw [positiveRatioOrbitInterpret_val, positiveRatioOrbitInterpret_val] at hval
  exact ArithmeticFromLogic.embed_injective
    (ArithmeticFromLogic.generatorOfLawsOfLogic h) hval

theorem positiveRatio_faithful
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    FaithfulArithmeticInterpretation (ofPositiveRatioComparison C h) where
  injective := by
    intro a b hab
    exact positiveRatio_interpret_injective C h hab
  zero_step_noncollapse := by
    intro n hcollapse
    exact LogicNat.zero_ne_succ n (positiveRatio_interpret_injective C h hcollapse)

end LogicRealization

end Foundation
end RecognitionPhysics.Derivation
