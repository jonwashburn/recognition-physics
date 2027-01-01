import RecognitionPhysics.Derivation.Foundation.UniversalForcing.CanonicalIso

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing

open ArithmeticFromLogic
open ArithmeticOf (logicNatPeano)

universe v w

def foldHom (R : LogicRealization.{0, v}) :
    PeanoObject.Hom (forcedArith R).peano logicNatPeano where
  toFun := fun x => R.orbitEquivLogicNat x
  map_zero := R.orbitEquiv_zero
  map_step := R.orbitEquiv_step

@[simp] theorem foldHom_toFun (R : LogicRealization.{0, v})
    (x : (forcedArith R).peano.carrier) :
    (foldHom R).toFun x = R.orbitEquivLogicNat x := rfl

theorem fold_iso_compat (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w})
    (x : (forcedArith R).peano.carrier) :
    S.orbitEquivLogicNat ((universalForcingPeanoEquiv R S).toEquiv x)
      = R.orbitEquivLogicNat x := by
  have h := (forcedArith R).initial.uniq logicNatPeano
    (PeanoObject.Hom.comp (foldHom S) (universalForcingPeanoEquiv R S).toHom)
    (foldHom R)
  exact congrFun h x

noncomputable def forcedZero (R : LogicRealization.{0, v}) :
    (forcedArith R).peano.carrier :=
  R.orbitEquivLogicNat.symm 0

noncomputable def forcedOne (R : LogicRealization.{0, v}) :
    (forcedArith R).peano.carrier :=
  R.orbitEquivLogicNat.symm 1

noncomputable def forcedAdd (R : LogicRealization.{0, v})
    (a b : (forcedArith R).peano.carrier) : (forcedArith R).peano.carrier :=
  R.orbitEquivLogicNat.symm (R.orbitEquivLogicNat a + R.orbitEquivLogicNat b)

noncomputable def forcedMul (R : LogicRealization.{0, v})
    (a b : (forcedArith R).peano.carrier) : (forcedArith R).peano.carrier :=
  R.orbitEquivLogicNat.symm (R.orbitEquivLogicNat a * R.orbitEquivLogicNat b)

def forcedLe (R : LogicRealization.{0, v})
    (a b : (forcedArith R).peano.carrier) : Prop :=
  R.orbitEquivLogicNat a ≤ R.orbitEquivLogicNat b

theorem iso_map_forcedZero (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w}) :
    (universalForcingPeanoEquiv R S).toEquiv (forcedZero R) = forcedZero S := by
  apply S.orbitEquivLogicNat.injective
  simp only [forcedZero, fold_iso_compat, Equiv.apply_symm_apply]

theorem iso_map_forcedOne (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w}) :
    (universalForcingPeanoEquiv R S).toEquiv (forcedOne R) = forcedOne S := by
  apply S.orbitEquivLogicNat.injective
  simp only [forcedOne, fold_iso_compat, Equiv.apply_symm_apply]

theorem iso_map_forcedAdd (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w})
    (a b : (forcedArith R).peano.carrier) :
    (universalForcingPeanoEquiv R S).toEquiv (forcedAdd R a b)
      = forcedAdd S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b) := by
  apply S.orbitEquivLogicNat.injective
  simp only [forcedAdd, fold_iso_compat, Equiv.apply_symm_apply]

theorem iso_map_forcedMul (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w})
    (a b : (forcedArith R).peano.carrier) :
    (universalForcingPeanoEquiv R S).toEquiv (forcedMul R a b)
      = forcedMul S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b) := by
  apply S.orbitEquivLogicNat.injective
  simp only [forcedMul, fold_iso_compat, Equiv.apply_symm_apply]

theorem iso_map_forcedLe (R : LogicRealization.{0, v}) (S : LogicRealization.{0, w})
    (a b : (forcedArith R).peano.carrier) :
    forcedLe R a b
      ↔ forcedLe S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b) := by
  simp only [forcedLe, fold_iso_compat]

structure ForcedOrderedSemiringIsoCert where
  preserves_zero : ∀ (R S : LogicRealization.{0, 0}),
    (universalForcingPeanoEquiv R S).toEquiv (forcedZero R) = forcedZero S
  preserves_one : ∀ (R S : LogicRealization.{0, 0}),
    (universalForcingPeanoEquiv R S).toEquiv (forcedOne R) = forcedOne S
  preserves_add : ∀ (R S : LogicRealization.{0, 0}) (a b : (forcedArith R).peano.carrier),
    (universalForcingPeanoEquiv R S).toEquiv (forcedAdd R a b)
      = forcedAdd S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b)
  preserves_mul : ∀ (R S : LogicRealization.{0, 0}) (a b : (forcedArith R).peano.carrier),
    (universalForcingPeanoEquiv R S).toEquiv (forcedMul R a b)
      = forcedMul S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b)
  preserves_le : ∀ (R S : LogicRealization.{0, 0}) (a b : (forcedArith R).peano.carrier),
    forcedLe R a b
      ↔ forcedLe S ((universalForcingPeanoEquiv R S).toEquiv a)
          ((universalForcingPeanoEquiv R S).toEquiv b)

noncomputable def forcedOrderedSemiringIsoCert : ForcedOrderedSemiringIsoCert where
  preserves_zero := fun R S => iso_map_forcedZero R S
  preserves_one := fun R S => iso_map_forcedOne R S
  preserves_add := fun R S => iso_map_forcedAdd R S
  preserves_mul := fun R S => iso_map_forcedMul R S
  preserves_le := fun R S => iso_map_forcedLe R S

end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
