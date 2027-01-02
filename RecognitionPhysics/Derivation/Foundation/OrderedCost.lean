import RecognitionPhysics.Derivation.Foundation.CountBrackets
import RecognitionPhysics.Foundation.NativeReporting

namespace RecognitionPhysics.Derivation.Foundation.OrderedCost

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets

theorem cost_formula {x : ℝ} (hx : 0 < x) : Jcost x = (x - 1) ^ 2 / (2 * x) := by
  rw [Jcost]
  field_simp
  ring

theorem cost_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Jcost x := by
  rw [cost_formula hx]
  positivity

theorem cost_pos_iff {x : ℝ} (hx : 0 < x) : 0 < Jcost x ↔ x ≠ 1 := by
  constructor
  · rintro h rfl
    norm_num [Jcost] at h
  · intro h
    rw [cost_formula hx]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by positivity)

theorem cost_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Jcost y - Jcost x = (y - x) * (x * y - 1) / (2 * x * y) := by
  unfold Jcost
  field_simp
  ring

theorem cost_ordered : Ordered Jcost := by
  constructor
  · intro x y hx hxy hy
    have hp := hx.trans_le hxy
    have hprod : x * y ≤ 1 := by nlinarith
    rw [← sub_nonpos, cost_difference hx hp]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hprod))
      (by positivity)
  · intro x y hx hxy
    have hp := zero_lt_one.trans_le hx
    have hq := hp.trans_le hxy
    have hprod : 1 ≤ x * y := by nlinarith
    rw [← sub_nonneg, cost_difference hp hq]
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)) (by positivity)

def affineCost (g e : ℝ) (x : ℝ) : ℝ := g * Jcost x + e

theorem affine_continuous (g e : ℝ) : ContinuousOn (affineCost g e) (Set.Ioi 0) :=
  (continuousOn_const.mul jcost_continuousOn).add continuousOn_const

theorem affine_ordered {g : ℝ} (hg : 0 ≤ g) (e : ℝ) : Ordered (affineCost g e) := by
  constructor
  · intro x y hx hxy hy
    exact add_le_add_left (mul_le_mul_of_nonneg_left (cost_ordered.1 x y hx hxy hy) hg) e
  · intro x y hx hxy
    exact add_le_add_left (mul_le_mul_of_nonneg_left (cost_ordered.2 x y hx hxy) hg) e

theorem ordered_of_affine {F : ℝ → ℝ} {g e : ℝ} (hg : 0 ≤ g)
    (h : ∀ x, 0 < x → F x = affineCost g e x) : Ordered F := by
  constructor
  · intro x y hx hxy hy
    rw [h x hx, h y (hx.trans_le hxy)]
    exact (affine_ordered hg e).1 x y hx hxy hy
  · intro x y hx hxy
    have hp := zero_lt_one.trans_le hx
    rw [h x hp, h y (hp.trans_le hxy)]
    exact (affine_ordered hg e).2 x y hx hxy

end

end RecognitionPhysics.Derivation.Foundation.OrderedCost
