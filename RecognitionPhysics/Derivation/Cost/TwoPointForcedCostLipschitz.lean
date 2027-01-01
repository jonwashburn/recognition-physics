import RecognitionPhysics.Derivation.Cost.AczelClassification

namespace RecognitionPhysics.Derivation
namespace Cost
namespace TwoPointForcedCostLipschitz

open FunctionalEquation

noncomputable section

private theorem jcost_two_point_factor (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Jcost x - Jcost y = (x - y) * (1 - 1 / (x * y)) / 2 := by
  unfold Jcost
  field_simp [hx, hy]
  ring

theorem two_point_forced_cost_lipschitz
    (F : ℝ → ℝ) (hF : PrimitiveCostHypotheses F)
    (hKernel : AczelRegularityKernel (H F))
    (X x y : ℝ) (hx1 : 1 ≤ x) (hxX : x ≤ X) (hy1 : 1 ≤ y) (hyX : y ≤ X) :
    |F x - F y| ≤ ((1 - 1 / X ^ 2) / 2) * |x - y| := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx1
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hy1
  have hX1 : (1 : ℝ) ≤ X := le_trans hx1 hxX
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hX1

  have hforce := primitive_to_uniqueness_of_kernel F hF hKernel
  have hFx : F x = Jcost x := hforce x hx0
  have hFy : F y = Jcost y := hforce y hy0
  rw [hFx, hFy]
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hyne : y ≠ 0 := ne_of_gt hy0
  have hfactor := jcost_two_point_factor x y hxne hyne
  have hxy_pos : (0 : ℝ) < x * y := mul_pos hx0 hy0
  have hxy_ge : (1 : ℝ) ≤ x * y := by
    have := mul_le_mul hx1 hy1 (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hx0)
    simpa using this
  have hxy_le : x * y ≤ X ^ 2 := by
    have hmul : x * y ≤ X * X :=
      mul_le_mul hxX hyX (le_of_lt hy0) (le_of_lt hX0)
    simpa [pow_two] using hmul
  have hinv_le : (1 : ℝ) / (x * y) ≤ 1 :=
    (div_le_one hxy_pos).mpr hxy_ge
  have hfac_nonneg : (0 : ℝ) ≤ 1 - 1 / (x * y) := sub_nonneg.mpr hinv_le
  have hinv_ge : (1 : ℝ) / X ^ 2 ≤ 1 / (x * y) :=
    one_div_le_one_div_of_le hxy_pos hxy_le
  have hfac_le : 1 - 1 / (x * y) ≤ 1 - 1 / X ^ 2 := by linarith
  have hhalf_nonneg : (0 : ℝ) ≤ (1 - 1 / (x * y)) / 2 :=
    div_nonneg hfac_nonneg (by norm_num)
  have habs :
      |Jcost x - Jcost y| = |x - y| * ((1 - 1 / (x * y)) / 2) := by
    rw [hfactor]
    have hrew :
        (x - y) * (1 - 1 / (x * y)) / 2 =
          (x - y) * ((1 - 1 / (x * y)) / 2) := by ring
    rw [hrew, abs_mul, abs_of_nonneg hhalf_nonneg]
  have hconst_le :
      (1 - 1 / (x * y)) / 2 ≤ (1 - 1 / X ^ 2) / 2 :=
    div_le_div_of_nonneg_right hfac_le (by norm_num)
  calc
    |Jcost x - Jcost y|
        = |x - y| * ((1 - 1 / (x * y)) / 2) := habs
    _ ≤ |x - y| * ((1 - 1 / X ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hconst_le (abs_nonneg _)
    _ = ((1 - 1 / X ^ 2) / 2) * |x - y| := mul_comm _ _

end

end TwoPointForcedCostLipschitz
end Cost
end RecognitionPhysics.Derivation
