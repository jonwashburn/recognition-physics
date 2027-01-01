import RecognitionPhysics.Derivation.Foundation.ArithmeticOf

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing

def arithmeticOf (R : LogicRealization) : ArithmeticOf R :=
  ArithmeticOf.extracted R

noncomputable def arithmetic_invariant
    (R S : LogicRealization) :
    (arithmeticOf R).peano.carrier ≃ (arithmeticOf S).peano.carrier :=
  ArithmeticOf.equivOfInitial (arithmeticOf R) (arithmeticOf S)

noncomputable def arith_universal_initial (R : LogicRealization) :
    (arithmeticOf R).peano.carrier ≃ ArithmeticFromLogic.LogicNat :=
  R.orbitEquivLogicNat

noncomputable def universal_forcing (R S : LogicRealization) :
    (arithmeticOf R).peano.carrier ≃ (arithmeticOf S).peano.carrier :=
  ArithmeticOf.equivOfInitial (arithmeticOf R) (arithmeticOf S)

noncomputable def continuous_positive_ratio_arithmetic_invariant
    (C : LogicAsFunctionalEquation.ComparisonOperator)
    (h : LogicAsFunctionalEquation.SatisfiesLawsOfLogic C)
    (S : LogicRealization.{0, 0}) :
    (arithmeticOf (LogicRealization.ofPositiveRatioComparison C h)).peano.carrier
      ≃ (arithmeticOf S).peano.carrier :=
  ArithmeticOf.equivOfInitial
    (arithmeticOf (LogicRealization.ofPositiveRatioComparison C h)) (arithmeticOf S)

theorem peano_surface (R : LogicRealization) :
    ArithmeticOf.PeanoSurface (arithmeticOf R) :=
  ArithmeticOf.extracted_peanoSurface R

structure UniversalForcingCert where
  invariant :
    ∀ R S : LogicRealization.{0, 0},
      (arithmeticOf R).peano.carrier ≃ (arithmeticOf S).peano.carrier
  to_reference :
    ∀ R : LogicRealization.{0, 0},
      (arithmeticOf R).peano.carrier ≃ ArithmeticFromLogic.LogicNat
  peano :
    ∀ R : LogicRealization.{0, 0},
      ArithmeticOf.PeanoSurface (arithmeticOf R)
  continuous_positive_ratio_invariant :
    ∀ (C : LogicAsFunctionalEquation.ComparisonOperator)
      (h : LogicAsFunctionalEquation.SatisfiesLawsOfLogic C)
      (S : LogicRealization.{0, 0}),
      (arithmeticOf (LogicRealization.ofPositiveRatioComparison C h)).peano.carrier
        ≃ (arithmeticOf S).peano.carrier

noncomputable def universalForcingCert : UniversalForcingCert where
  invariant := fun R S => by
    change R.Orbit ≃ S.Orbit
    exact R.orbitEquivLogicNat.trans S.orbitEquivLogicNat.symm
  to_reference := fun R => by
    change R.Orbit ≃ ArithmeticFromLogic.LogicNat
    exact R.orbitEquivLogicNat
  peano := fun R => peano_surface R
  continuous_positive_ratio_invariant := fun C h S =>
    by
      change ArithmeticFromLogic.LogicNat ≃ S.Orbit
      exact S.orbitEquivLogicNat.symm

theorem forced_arithmetic_surfaces_equivalent (R S : LogicRealization.{0, 0}) :
    Nonempty ((arithmeticOf R).peano.carrier ≃ (arithmeticOf S).peano.carrier) :=
  ⟨by
    change R.Orbit ≃ S.Orbit
    exact R.orbitEquivLogicNat.trans S.orbitEquivLogicNat.symm⟩

end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
