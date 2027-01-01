import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace EulerMascheroni

open Real

noncomputable abbrev gamma : ℝ := Real.eulerMascheroniConstant

theorem gamma_pos : 0 < gamma :=
  lt_trans (by norm_num : (0 : ℝ) < 1/2) Real.one_half_lt_eulerMascheroniConstant

theorem gamma_lt_two_thirds : gamma < 2/3 :=
  Real.eulerMascheroniConstant_lt_two_thirds

theorem gamma_numerical_bounds : (1/2 : ℝ) < gamma ∧ gamma < 2/3 :=
  ⟨Real.one_half_lt_eulerMascheroniConstant, Real.eulerMascheroniConstant_lt_two_thirds⟩

theorem euler_mascheroni_bounds : 0 < gamma ∧ gamma < 1 :=
  ⟨gamma_pos, lt_of_lt_of_le gamma_lt_two_thirds (by norm_num)⟩

theorem gamma_ne_zero : gamma ≠ 0 := ne_of_gt gamma_pos

def target_gamma_irrational : Prop := Irrational gamma

end EulerMascheroni
end Constants
end RecognitionPhysics.Derivation
