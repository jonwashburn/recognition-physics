import Mathlib

/-!
# A smoothness implication

This class states the implication used in the proofs downstream.
AczelProof supplies the instance by a proof for every function meeting
the three requirements.
-/

namespace RecognitionPhysics.Derivation
namespace Cost
namespace FunctionalEquation

open Real

class AczelSmoothnessPackage : Prop where
  smooth_of_dAlembert :
    ∀ (H : ℝ → ℝ),
      H 0 = 1 →
      Continuous H →
      (∀ t u, H (t + u) + H (t - u) = 2 * H t * H u) →
      ContDiff ℝ ⊤ H

theorem aczel_dAlembert_smooth [AczelSmoothnessPackage] (H : ℝ → ℝ)
    (h_one : H 0 = 1)
    (h_cont : Continuous H)
    (h_dAlembert : ∀ t u, H (t + u) + H (t - u) = 2 * H t * H u) :
    ContDiff ℝ ⊤ H :=
  AczelSmoothnessPackage.smooth_of_dAlembert H h_one h_cont h_dAlembert

end FunctionalEquation
end Cost
end RecognitionPhysics.Derivation
