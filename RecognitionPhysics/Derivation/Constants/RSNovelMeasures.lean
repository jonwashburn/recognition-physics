import Mathlib

import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Constants
namespace RSNovelMeasures

open Cost

abbrev RecognitionCost := ℝ

@[simp] noncomputable def Jcost_measure (x : ℝ) : RecognitionCost := Jcost x

theorem Jcost_at_unity : Jcost_measure 1 = 0 := Jcost_unit0

theorem Jcost_symmetric (x : ℝ) (hx : 0 < x) :
    Jcost_measure x = Jcost_measure (1/x) := by
  simp only [Jcost_measure]
  have : (1 : ℝ) / x = x⁻¹ := one_div x
  rw [this]
  exact Jcost_symm hx

@[simp] def shimmerPeriod : ℕ := 360

theorem shimmer_is_lcm : shimmerPeriod = Nat.lcm 8 45 := by decide

end RSNovelMeasures
end Constants
end RecognitionPhysics.Derivation
