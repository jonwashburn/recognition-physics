import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.Derivation

namespace RecognitionPhysics.Derivation
namespace Constants
namespace Consistency

noncomputable section

open Real

noncomputable def tau0_SI : ℝ :=
  sqrt ((Derivation.hbar_codata) * (Derivation.G_codata) /
        (Real.pi * (Derivation.c_codata) ^ 3)) / Derivation.c_codata

theorem tau0_SI_eq_derivation : tau0_SI = Derivation.tau0 := by
  unfold tau0_SI Derivation.tau0
  rfl

lemma tau0_SI_pos : 0 < tau0_SI := by
  rw [tau0_SI_eq_derivation]
  exact Derivation.tau0_pos

noncomputable def octave_SI : ℝ := 8 * tau0_SI

lemma octave_SI_pos : 0 < octave_SI := by
  unfold octave_SI
  exact mul_pos (by norm_num : (0 : ℝ) < 8) tau0_SI_pos

theorem phi_consistency :
    Constants.phi = RecognitionPhysics.Derivation.Constants.phi := rfl

end
end Consistency
end Constants
end RecognitionPhysics.Derivation
