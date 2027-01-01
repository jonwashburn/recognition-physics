import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight
import RecognitionPhysics.Derivation.Constants.GapWeight.Formula

namespace RecognitionPhysics.Derivation
namespace Constants
namespace GapWeightDerivation

open Complex

open RecognitionPhysics.Derivation.Constants.GapWeight

theorem phi_pow_8_fibonacci : phi ^ 8 = 21 * phi + 13 := by

  exact Constants.phi_eighth_eq

theorem w8_dft_candidate_pos : 0 < w8_dft_candidate :=
  GapWeight.w8_dft_candidate_pos

noncomputable def f_gap_dft_candidate : ℝ := w8_dft_candidate * Real.log phi

theorem f_gap_dft_candidate_pos : 0 < f_gap_dft_candidate := by
  unfold f_gap_dft_candidate
  apply mul_pos w8_dft_candidate_pos (Real.log_pos one_lt_phi)

end GapWeightDerivation
end Constants
end RecognitionPhysics.Derivation
