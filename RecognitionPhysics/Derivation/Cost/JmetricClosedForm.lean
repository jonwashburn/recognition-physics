import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost

theorem Jmetric_eq_sqrt_sq_div {x : ℝ} (hx : x ≠ 0) :
    Jmetric x = Real.sqrt ((x - 1) ^ 2 / x) := by
  unfold Jmetric
  rw [Jcost_eq_sq hx]
  have harg : 2 * ((x - 1) ^ 2 / (2 * x)) = (x - 1) ^ 2 / x := by
    field_simp [hx]
  rw [harg]

end Cost
end RecognitionPhysics.Derivation
