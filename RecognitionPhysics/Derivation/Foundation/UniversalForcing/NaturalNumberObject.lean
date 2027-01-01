import RecognitionPhysics.Derivation.Foundation.UniversalForcing
import RecognitionPhysics.Derivation.Foundation.UniversalForcing.Strict.DiscreteBoolean

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing

open ArithmeticFromLogic

universe u

structure IsNaturalNumberObject {N : Type u} (z : N) (s : N → N) where
  recursor : ∀ {X : Type u}, X → (X → X) → N → X
  recursor_zero : ∀ {X : Type u} (x : X) (f : X → X), recursor x f z = x
  recursor_step : ∀ {X : Type u} (x : X) (f : X → X) (n : N),
    recursor x f (s n) = f (recursor x f n)
  recursor_unique : ∀ {X : Type u} (x : X) (f : X → X) (h : N → X),
    h z = x → (∀ n, h (s n) = f (h n)) → ∀ n, h n = recursor x f n

namespace IsNaturalNumberObject

variable {N : Type u} {z : N} {s : N → N}

def toPeano (_h : IsNaturalNumberObject z s) : PeanoObject where
  carrier := N
  zero := z
  step := s

def isInitial (h : IsNaturalNumberObject z s) :
    PeanoObject.IsInitial (toPeano h) where
  lift := fun B =>
    { toFun := h.recursor B.zero B.step
      map_zero := h.recursor_zero B.zero B.step
      map_step := fun n => h.recursor_step B.zero B.step n }
  uniq := by
    intro B f g
    funext n
    have hf := h.recursor_unique B.zero B.step f.toFun f.map_zero f.map_step n
    have hg := h.recursor_unique B.zero B.step g.toFun g.map_zero g.map_step n
    rw [hf, hg]

end IsNaturalNumberObject

def logicNat_isNNO :
    IsNaturalNumberObject (N := LogicNat) LogicNat.identity LogicNat.step where
  recursor := fun {X} x f => ArithmeticOf.logicNatFold ⟨X, x, f⟩
  recursor_zero := fun _ _ => rfl
  recursor_step := fun _ _ _ => rfl
  recursor_unique := by
    intro X x f h hz hs n
    induction n with
    | identity => exact hz
    | step n ih =>
        calc
          h (LogicNat.step n) = f (h n) := hs n
          _ = f (ArithmeticOf.logicNatFold ⟨X, x, f⟩ n) := by rw [ih]
          _ = ArithmeticOf.logicNatFold ⟨X, x, f⟩ (LogicNat.step n) := rfl

noncomputable def realizationOrbit_isNNO.{u₁, v₁} (R : LogicRealization.{u₁, v₁}) :
    IsNaturalNumberObject (N := R.Orbit) R.orbitZero R.orbitStep where
  recursor := fun {X} x f n =>
    @ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ (R.orbitEquivLogicNat n)
  recursor_zero := fun {X} x f => by
    show @ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ (R.orbitEquivLogicNat R.orbitZero) = x
    rw [R.orbitEquiv_zero]
    rfl
  recursor_step := fun {X} x f n => by
    show @ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ (R.orbitEquivLogicNat (R.orbitStep n)) =
      f (@ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ (R.orbitEquivLogicNat n))
    rw [R.orbitEquiv_step]
    rfl
  recursor_unique := by
    intro X x f h hz hs n
    have hlogic_zero :
        (h ∘ R.orbitEquivLogicNat.symm) LogicNat.zero = x := by
      simp only [Function.comp_apply]
      have hsymm0 : R.orbitEquivLogicNat.symm LogicNat.zero = R.orbitZero := by
        apply R.orbitEquivLogicNat.injective
        simp [R.orbitEquiv_zero]
      rw [hsymm0]
      exact hz
    have hlogic_step : ∀ k,
        (h ∘ R.orbitEquivLogicNat.symm) (LogicNat.step k) =
          f ((h ∘ R.orbitEquivLogicNat.symm) k) := by
      intro k
      simp only [Function.comp_apply]
      have hsymm_step :
          R.orbitEquivLogicNat.symm (LogicNat.step k) =
            R.orbitStep (R.orbitEquivLogicNat.symm k) := by
        apply R.orbitEquivLogicNat.injective
        rw [R.orbitEquiv_step]
        simp
      rw [hsymm_step]
      exact hs (R.orbitEquivLogicNat.symm k)
    have huniq :
        ∀ k, (h ∘ R.orbitEquivLogicNat.symm) k =
          @ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ k := by
      intro k
      induction k with
      | identity => exact hlogic_zero
      | step k ih =>
          calc
            (h ∘ R.orbitEquivLogicNat.symm) (LogicNat.step k)
                = f ((h ∘ R.orbitEquivLogicNat.symm) k) := hlogic_step k
            _ = f (@ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ k) := by rw [ih]
            _ = @ArithmeticOf.logicNatFold.{u₁} ⟨X, x, f⟩ (LogicNat.step k) := rfl
    have hh : h n = (h ∘ R.orbitEquivLogicNat.symm) (R.orbitEquivLogicNat n) := by
      simp [Function.comp_apply]
    rw [hh, huniq]

noncomputable def forcedArithmetic_isNNO.{u₁, v₁} (R : LogicRealization.{u₁, v₁}) :
    IsNaturalNumberObject
      (N := (arithmeticOf R).peano.carrier)
      (arithmeticOf R).peano.zero
      (arithmeticOf R).peano.step :=
  realizationOrbit_isNNO R

def IsNaturalNumberObject.equiv
    {N₁ N₂ : Type u} {z₁ : N₁} {s₁ : N₁ → N₁} {z₂ : N₂} {s₂ : N₂ → N₂}
    (h₁ : IsNaturalNumberObject z₁ s₁) (h₂ : IsNaturalNumberObject z₂ s₂) :
    N₁ ≃ N₂ where
  toFun := h₁.recursor z₂ s₂
  invFun := h₂.recursor z₁ s₁
  left_inv := by
    intro n
    have hcomp_zero : (h₂.recursor z₁ s₁) ((h₁.recursor z₂ s₂) z₁) = z₁ := by
      rw [h₁.recursor_zero, h₂.recursor_zero]
    have hcomp_step : ∀ k,
        (h₂.recursor z₁ s₁) ((h₁.recursor z₂ s₂) (s₁ k)) =
          s₁ ((h₂.recursor z₁ s₁) ((h₁.recursor z₂ s₂) k)) := by
      intro k
      rw [h₁.recursor_step, h₂.recursor_step]
    have hid_zero : (id : N₁ → N₁) z₁ = z₁ := rfl
    have hid_step : ∀ k, (id : N₁ → N₁) (s₁ k) = s₁ ((id : N₁ → N₁) k) := by
      intro k; rfl
    have huniq_id := h₁.recursor_unique z₁ s₁ id hid_zero hid_step n
    have huniq_comp := h₁.recursor_unique z₁ s₁
      (fun k => (h₂.recursor z₁ s₁) ((h₁.recursor z₂ s₂) k))
      hcomp_zero hcomp_step n
    rw [huniq_comp]
    exact huniq_id.symm
  right_inv := by
    intro n
    have hcomp_zero : (h₁.recursor z₂ s₂) ((h₂.recursor z₁ s₁) z₂) = z₂ := by
      rw [h₂.recursor_zero, h₁.recursor_zero]
    have hcomp_step : ∀ k,
        (h₁.recursor z₂ s₂) ((h₂.recursor z₁ s₁) (s₂ k)) =
          s₂ ((h₁.recursor z₂ s₂) ((h₂.recursor z₁ s₁) k)) := by
      intro k
      rw [h₂.recursor_step, h₁.recursor_step]
    have hid_zero : (id : N₂ → N₂) z₂ = z₂ := rfl
    have hid_step : ∀ k, (id : N₂ → N₂) (s₂ k) = s₂ ((id : N₂ → N₂) k) := by
      intro k; rfl
    have huniq_id := h₂.recursor_unique z₂ s₂ id hid_zero hid_step n
    have huniq_comp := h₂.recursor_unique z₂ s₂
      (fun k => (h₁.recursor z₂ s₂) ((h₂.recursor z₁ s₁) k))
      hcomp_zero hcomp_step n
    rw [huniq_comp]
    exact huniq_id.symm

noncomputable def realizationOrbit_equiv_logicNat (R : LogicRealization.{0, 0}) :
    R.Orbit ≃ LogicNat :=
  IsNaturalNumberObject.equiv (realizationOrbit_isNNO R) logicNat_isNNO

noncomputable def universal_forcing_via_NNO
    (R S : LogicRealization.{0, 0}) : R.Orbit ≃ S.Orbit :=
  IsNaturalNumberObject.equiv (realizationOrbit_isNNO R) (realizationOrbit_isNNO S)

namespace Strict.DiscreteBoolean

open RecognitionPhysics.Derivation.Foundation.UniversalForcing.Strict

private theorem xorBool_true (b : Bool) : xorBool true b = !b := by
  cases b <;> rfl

theorem interpret_eq_parity (n : LogicNat) :
    StrictLogicRealization.interpret strictBooleanRealization n =
      Nat.bodd (LogicNat.toNat n) := by
  induction n with
  | identity => rfl
  | step n ih =>
      show xorBool true (StrictLogicRealization.interpret strictBooleanRealization n) =
        Nat.bodd (Nat.succ (LogicNat.toNat n))
      rw [xorBool_true, ih, Nat.bodd_succ]

theorem interpret_collapses :
    ¬ Function.Injective
      (StrictLogicRealization.interpret strictBooleanRealization) := by
  intro hinj
  have h0 :
      StrictLogicRealization.interpret strictBooleanRealization LogicNat.identity =
        Nat.bodd 0 := interpret_eq_parity _
  have h2 :
      StrictLogicRealization.interpret strictBooleanRealization
        (LogicNat.step (LogicNat.step LogicNat.identity)) =
          Nat.bodd 2 := interpret_eq_parity _
  have hbodd : (Nat.bodd 0 : Bool) = Nat.bodd 2 := by decide
  have hboth :
      StrictLogicRealization.interpret strictBooleanRealization LogicNat.identity =
        StrictLogicRealization.interpret strictBooleanRealization
          (LogicNat.step (LogicNat.step LogicNat.identity)) := by
    rw [h0, h2, hbodd]
  have hne : LogicNat.identity ≠ LogicNat.step (LogicNat.step LogicNat.identity) :=
    LogicNat.zero_ne_succ _
  exact hne (hinj hboth)

def boolean_freeOrbit_isNNO :
    IsNaturalNumberObject
      (N := StrictLogicRealization.FreeOrbit strictBooleanRealization)
      LogicNat.identity LogicNat.step :=
  logicNat_isNNO

end Strict.DiscreteBoolean

end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
