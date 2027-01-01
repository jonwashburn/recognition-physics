import RecognitionPhysics.Derivation.Foundation.UniversalForcing

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing

open ArithmeticFromLogic

universe u v w

abbrev forcedArith (R : LogicRealization.{u, v}) :
    ArithmeticOf.{u, v, u, u, u} R :=
  arithmeticOf R

structure PeanoEquiv (A B : PeanoObject.{u}) where
  toEquiv : A.carrier ≃ B.carrier
  map_zero : toEquiv A.zero = B.zero
  map_step : ∀ x, toEquiv (A.step x) = B.step (toEquiv x)

namespace PeanoEquiv

def toHom {A B : PeanoObject.{u}} (e : PeanoEquiv A B) : PeanoObject.Hom A B where
  toFun := e.toEquiv
  map_zero := e.map_zero
  map_step := e.map_step

end PeanoEquiv

theorem equivOfInitial_map_zero (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w}) :
    (ArithmeticOf.equivOfInitial (forcedArith R) (forcedArith S))
        (forcedArith R).peano.zero
      = (forcedArith S).peano.zero :=
  ((forcedArith R).initial.lift (forcedArith S).peano).map_zero

theorem equivOfInitial_map_step (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w})
    (x : (forcedArith R).peano.carrier) :
    (ArithmeticOf.equivOfInitial (forcedArith R) (forcedArith S))
        ((forcedArith R).peano.step x)
      = (forcedArith S).peano.step
          ((ArithmeticOf.equivOfInitial (forcedArith R) (forcedArith S)) x) :=
  ((forcedArith R).initial.lift (forcedArith S).peano).map_step x

noncomputable def universalForcingPeanoEquiv
    (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w}) :
    PeanoEquiv (forcedArith R).peano (forcedArith S).peano where
  toEquiv := ArithmeticOf.equivOfInitial (forcedArith R) (forcedArith S)
  map_zero := equivOfInitial_map_zero R S
  map_step := equivOfInitial_map_step R S

@[simp] theorem universalForcingPeanoEquiv_toEquiv
    (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w}) :
    (universalForcingPeanoEquiv R S).toEquiv
      = ArithmeticOf.equivOfInitial (forcedArith R) (forcedArith S) :=
  rfl

theorem peanoEquiv_unique (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w})
    (e₁ e₂ : PeanoEquiv (forcedArith R).peano (forcedArith S).peano) :
    (e₁.toEquiv : (forcedArith R).peano.carrier → (forcedArith S).peano.carrier)
      = (e₂.toEquiv : (forcedArith R).peano.carrier → (forcedArith S).peano.carrier) :=
  (forcedArith R).initial.uniq (forcedArith S).peano e₁.toHom e₂.toHom

theorem hom_eq_universalForcing (R : LogicRealization.{u, v}) (S : LogicRealization.{u, w})
    (f : PeanoObject.Hom (forcedArith R).peano (forcedArith S).peano) :
    f.toFun = (universalForcingPeanoEquiv R S).toEquiv :=
  (forcedArith R).initial.uniq (forcedArith S).peano f
    ((forcedArith R).initial.lift (forcedArith S).peano)

structure UniversalForcingIsoCert where

  iso : ∀ R S : LogicRealization.{0, 0},
    PeanoEquiv (forcedArith R).peano (forcedArith S).peano

  unique : ∀ (R S : LogicRealization.{0, 0})
      (e₁ e₂ : PeanoEquiv (forcedArith R).peano (forcedArith S).peano),
      (e₁.toEquiv : (forcedArith R).peano.carrier → (forcedArith S).peano.carrier)
        = e₂.toEquiv

noncomputable def universalForcingIsoCert : UniversalForcingIsoCert where
  iso := fun R S => universalForcingPeanoEquiv R S
  unique := fun R S => peanoEquiv_unique R S

end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
