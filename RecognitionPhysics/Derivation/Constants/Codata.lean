import Mathlib

/-!
# Reference numbers

These are fixed decimal inputs. The lemmas establish positivity
and nonvanishing in the real numbers.
-/

namespace RecognitionPhysics.Derivation
namespace Constants

noncomputable section

namespace Codata

@[simp] noncomputable def c : ℝ := 299792458

@[simp] noncomputable def hbar : ℝ := 1.054571817e-34

@[simp] noncomputable def G : ℝ := 6.67430e-11

lemma c_pos : 0 < c := by unfold c; norm_num
lemma hbar_pos : 0 < hbar := by unfold hbar; norm_num
lemma G_pos : 0 < G := by unfold G; norm_num

lemma c_ne_zero : c ≠ 0 := ne_of_gt c_pos
lemma hbar_ne_zero : hbar ≠ 0 := ne_of_gt hbar_pos
lemma G_ne_zero : G ≠ 0 := ne_of_gt G_pos

end Codata

end

end Constants
end RecognitionPhysics.Derivation
