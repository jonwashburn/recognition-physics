import RecognitionPhysics.Derivation.Cost.FunctionalEquation
import RecognitionPhysics.Derivation.Cost.AczelProof

open RecognitionPhysics.Derivation

namespace RecognitionPhysics.Derivation
namespace Cost
namespace FunctionalEquation

open Real

theorem law_of_logic_forces_jcost_aczel (F : ℝ → ℝ)
    (hRecip : IsReciprocalCost F)
    (hNorm : IsNormalized F)
    (hComp : SatisfiesCompositionLaw F)
    (hCalib : IsCalibrated F)
    (hCont : ContinuousOn F (Set.Ioi 0)) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  exact law_of_logic_forces_jcost F hRecip hNorm hComp hCalib hCont

end FunctionalEquation
end Cost
end RecognitionPhysics.Derivation
