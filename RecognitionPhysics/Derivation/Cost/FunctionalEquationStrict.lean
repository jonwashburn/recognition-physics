import RecognitionPhysics.Derivation.Cost.AczelProof
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Cost
namespace FunctionalEquation

open Real

theorem law_of_logic_forces_jcost_of_log_calibration (F : ℝ → ℝ)
    [AczelSmoothnessPackage]
    (_hRecip : IsReciprocalCost F)
    (_hNorm : IsNormalized F)
    (hComp : SatisfiesCompositionLaw F)
    (_hCalib : IsCalibrated F)
    (hLogCalib : IsCalibratedLimit F) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x :=
  composition_logCurvature_forces_jcost F hComp hLogCalib

theorem composition_logCurvature_forces_jcost_unconditional (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x :=
  composition_logCurvature_forces_jcost F hComp hκ

end FunctionalEquation
end Cost
end RecognitionPhysics.Derivation
