import RecognitionPhysics.Derivation.Foundation.UniversalForcing

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace UniversalForcing
namespace ContinuousRealization

open LogicAsFunctionalEquation

noncomputable def continuousRealization
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    LogicRealization :=
  LogicRealization.ofPositiveRatioComparison C h

noncomputable def continuous_arith_equiv_logicNat
    (C : ComparisonOperator) (h : SatisfiesLawsOfLogic C) :
    (arithmeticOf (continuousRealization C h)).peano.carrier
      ≃ ArithmeticFromLogic.LogicNat :=
  (continuousRealization C h).orbitEquivLogicNat

end ContinuousRealization
end UniversalForcing
end Foundation
end RecognitionPhysics.Derivation
