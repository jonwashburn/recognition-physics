import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Foundation.PhiForcing

namespace RecognitionPhysics.Derivation
namespace Constants
namespace GravitationalConstant

open Real Constants

noncomputable def G_rs : ℝ := phi ^ 5 / bitNorm

theorem G_rs_pos : 0 < G_rs := by
  unfold G_rs
  apply div_pos
  · exact pow_pos phi_pos 5
  · exact bitNorm_pos

theorem gravitational_constant_unfolds :
    0 < G_rs ∧ G_rs = phi ^ 5 / bitNorm :=
  ⟨G_rs_pos, rfl⟩

theorem gravitational_constant_derived :
    0 < G_rs ∧ G_rs = phi ^ 5 / bitNorm :=
  gravitational_constant_unfolds

end GravitationalConstant
end Constants
end RecognitionPhysics.Derivation
