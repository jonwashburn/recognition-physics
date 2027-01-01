import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants

@[simp] lemma c_mul_tau0_eq_ell0 (U : RSUnits) : U.c * U.tau0 = U.ell0 := U.c_ell0_tau0

end Constants
end RecognitionPhysics.Derivation
