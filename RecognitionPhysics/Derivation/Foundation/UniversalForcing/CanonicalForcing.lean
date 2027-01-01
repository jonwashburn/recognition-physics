import RecognitionPhysics.Derivation.Foundation.ArithmeticOf
import RecognitionPhysics.Derivation.Foundation.UniversalForcing.StrictRealization

namespace RecognitionPhysics.Derivation
namespace Foundation

namespace ArithmeticOf

open ArithmeticFromLogic

universe u v u' v' w

variable {R : LogicRealization.{u, v}} {S : LogicRealization.{u', v'}}

@[simp] theorem equivOfInitial_map_zero
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S) :
    (equivOfInitial A B) A.peano.zero = B.peano.zero :=
  (A.initial.lift B.peano).map_zero

@[simp] theorem equivOfInitial_map_step
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S)
    (x : A.peano.carrier) :
    (equivOfInitial A B) (A.peano.step x) = B.peano.step ((equivOfInitial A B) x) :=
  (A.initial.lift B.peano).map_step x

theorem forcing_map_unique
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S)
    (f : A.peano.carrier → B.peano.carrier)
    (hz : f A.peano.zero = B.peano.zero)
    (hs : ∀ x, f (A.peano.step x) = B.peano.step (f x)) :
    f = (equivOfInitial A B).toFun := by
  have h := A.initial.uniq B.peano
      (⟨f, hz, hs⟩ : PeanoObject.Hom A.peano B.peano) (A.initial.lift B.peano)
  simpa [equivOfInitial] using h

theorem forcing_map_iff
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S)
    (f : A.peano.carrier → B.peano.carrier) :
    (f A.peano.zero = B.peano.zero ∧ ∀ x, f (A.peano.step x) = B.peano.step (f x))
      ↔ f = (equivOfInitial A B).toFun := by
  constructor
  · rintro ⟨hz, hs⟩
    exact forcing_map_unique A B f hz hs
  · rintro rfl
    exact ⟨equivOfInitial_map_zero A B, equivOfInitial_map_step A B⟩

theorem forcing_equiv_unique
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S)
    (e₁ e₂ : A.peano.carrier ≃ B.peano.carrier)
    (hz₁ : e₁ A.peano.zero = B.peano.zero)
    (hs₁ : ∀ x, e₁ (A.peano.step x) = B.peano.step (e₁ x))
    (hz₂ : e₂ A.peano.zero = B.peano.zero)
    (hs₂ : ∀ x, e₂ (A.peano.step x) = B.peano.step (e₂ x)) :
    (e₁ : A.peano.carrier → B.peano.carrier) = e₂ := by
  have h1 := forcing_map_unique A B (e₁ : A.peano.carrier → B.peano.carrier) hz₁ hs₁
  have h2 := forcing_map_unique A B (e₂ : A.peano.carrier → B.peano.carrier) hz₂ hs₂
  rw [h1, h2]

theorem universal_objective
    (A : ArithmeticOf.{u, v, w, w, w} R) (B : ArithmeticOf.{u', v', w, w, w} S) :
    ∃ e : A.peano.carrier ≃ B.peano.carrier,
      e A.peano.zero = B.peano.zero
      ∧ (∀ x, e (A.peano.step x) = B.peano.step (e x))
      ∧ (∀ f : A.peano.carrier → B.peano.carrier,
            f A.peano.zero = B.peano.zero →
            (∀ x, f (A.peano.step x) = B.peano.step (f x)) →
            f = e.toFun) :=
  ⟨equivOfInitial A B,
   equivOfInitial_map_zero A B,
   equivOfInitial_map_step A B,
   fun f hz hs => forcing_map_unique A B f hz hs⟩

end ArithmeticOf

namespace UniversalForcing
namespace Strict
namespace StrictLogicRealization

open ArithmeticFromLogic

@[simp] theorem universal_forcing_map_zero (R S : StrictLogicRealization.{0,0}) :
    (universal_forcing.{0,0,0,0,0,0} R S) (arith.{0,0,0} R).peano.zero
      = (arith.{0,0,0} S).peano.zero :=
  ((arith.{0,0,0} R).initial.lift (arith.{0,0,0} S).peano).map_zero

@[simp] theorem universal_forcing_map_step (R S : StrictLogicRealization.{0,0})
    (x : (arith.{0,0,0} R).peano.carrier) :
    (universal_forcing.{0,0,0,0,0,0} R S) ((arith.{0,0,0} R).peano.step x)
      = (arith.{0,0,0} S).peano.step ((universal_forcing.{0,0,0,0,0,0} R S) x) :=
  ((arith.{0,0,0} R).initial.lift (arith.{0,0,0} S).peano).map_step x

theorem universal_forcing_unique (R S : StrictLogicRealization.{0,0})
    (f : (arith.{0,0,0} R).peano.carrier → (arith.{0,0,0} S).peano.carrier)
    (hz : f (arith.{0,0,0} R).peano.zero = (arith.{0,0,0} S).peano.zero)
    (hs : ∀ x, f ((arith.{0,0,0} R).peano.step x) = (arith.{0,0,0} S).peano.step (f x)) :
    f = (universal_forcing.{0,0,0,0,0,0} R S).toFun := by
  have h := (arith.{0,0,0} R).initial.uniq (arith.{0,0,0} S).peano
      (⟨f, hz, hs⟩ : PeanoObject.Hom (arith.{0,0,0} R).peano (arith.{0,0,0} S).peano)
      ((arith.{0,0,0} R).initial.lift (arith.{0,0,0} S).peano)
  simpa [universal_forcing, ArithmeticOf.equivOfInitial] using h

theorem universal_forcing_iff (R S : StrictLogicRealization.{0,0})
    (f : (arith.{0,0,0} R).peano.carrier → (arith.{0,0,0} S).peano.carrier) :
    (f (arith.{0,0,0} R).peano.zero = (arith.{0,0,0} S).peano.zero
        ∧ ∀ x, f ((arith.{0,0,0} R).peano.step x) = (arith.{0,0,0} S).peano.step (f x))
      ↔ f = (universal_forcing.{0,0,0,0,0,0} R S).toFun := by
  constructor
  · rintro ⟨hz, hs⟩
    exact universal_forcing_unique R S f hz hs
  · rintro rfl
    exact ⟨universal_forcing_map_zero R S, universal_forcing_map_step R S⟩

theorem universal_forcing_equiv_unique (R S : StrictLogicRealization.{0,0})
    (e₁ e₂ : (arith.{0,0,0} R).peano.carrier ≃ (arith.{0,0,0} S).peano.carrier)
    (hz₁ : e₁ (arith.{0,0,0} R).peano.zero = (arith.{0,0,0} S).peano.zero)
    (hs₁ : ∀ x, e₁ ((arith.{0,0,0} R).peano.step x) = (arith.{0,0,0} S).peano.step (e₁ x))
    (hz₂ : e₂ (arith.{0,0,0} R).peano.zero = (arith.{0,0,0} S).peano.zero)
    (hs₂ : ∀ x, e₂ ((arith.{0,0,0} R).peano.step x) = (arith.{0,0,0} S).peano.step (e₂ x)) :
    (e₁ : (arith.{0,0,0} R).peano.carrier → (arith.{0,0,0} S).peano.carrier) = e₂ := by
  have h1 := universal_forcing_unique R S
      (e₁ : (arith.{0,0,0} R).peano.carrier → (arith.{0,0,0} S).peano.carrier) hz₁ hs₁
  have h2 := universal_forcing_unique R S
      (e₂ : (arith.{0,0,0} R).peano.carrier → (arith.{0,0,0} S).peano.carrier) hz₂ hs₂
  rw [h1, h2]

end StrictLogicRealization
end Strict

structure CanonicalForcingCert where

  exists_map : ∀ (R S : Strict.StrictLogicRealization.{0,0}),
      (Strict.StrictLogicRealization.arith.{0,0,0} R).peano.carrier ≃
        (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.carrier

  preserves_zero : ∀ (R S : Strict.StrictLogicRealization.{0,0}),
      (exists_map R S) (Strict.StrictLogicRealization.arith.{0,0,0} R).peano.zero
        = (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.zero

  preserves_step : ∀ (R S : Strict.StrictLogicRealization.{0,0})
      (x : (Strict.StrictLogicRealization.arith.{0,0,0} R).peano.carrier),
      (exists_map R S) ((Strict.StrictLogicRealization.arith.{0,0,0} R).peano.step x)
        = (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.step ((exists_map R S) x)

  unique : ∀ (R S : Strict.StrictLogicRealization.{0,0})
      (f : (Strict.StrictLogicRealization.arith.{0,0,0} R).peano.carrier →
            (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.carrier),
      f (Strict.StrictLogicRealization.arith.{0,0,0} R).peano.zero
          = (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.zero →
      (∀ x, f ((Strict.StrictLogicRealization.arith.{0,0,0} R).peano.step x)
            = (Strict.StrictLogicRealization.arith.{0,0,0} S).peano.step (f x)) →
      f = (exists_map R S).toFun

noncomputable def canonicalForcingCert_holds : CanonicalForcingCert where
  exists_map := fun R S => Strict.StrictLogicRealization.universal_forcing.{0,0,0,0,0,0} R S
  preserves_zero := fun R S => Strict.StrictLogicRealization.universal_forcing_map_zero R S
  preserves_step := fun R S x => Strict.StrictLogicRealization.universal_forcing_map_step R S x
  unique := fun R S f hz hs => Strict.StrictLogicRealization.universal_forcing_unique R S f hz hs

end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
