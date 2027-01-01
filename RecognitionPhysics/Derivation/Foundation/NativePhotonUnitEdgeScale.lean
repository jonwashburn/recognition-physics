import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitEdgeBudget

noncomputable section

def photonScale : ℝ := 4 / Real.pi

theorem photonScale_pos : 0 < photonScale := div_pos (by norm_num) Real.pi_pos

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitEdgeBudget
