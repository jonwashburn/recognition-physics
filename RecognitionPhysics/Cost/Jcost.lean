import Mathlib

/-!
# The canonical mismatch cost `J`

For a positive ratio `x`, the canonical cost is

  `J x = (x + 1/x)/2 - 1`.

It vanishes exactly at balance (`x = 1`), is symmetric under `x ↦ 1/x`, and is
positive everywhere else. Equivalently `J x = (x - 1)² / (2 x)`.

This file records the definition and its elementary properties. The
uniqueness theorem, which shows that `J` is the only function satisfying the
composition law with unit log curvature, is in
`RecognitionPhysics.Cost.Uniqueness`.
-/

namespace RecognitionPhysics
namespace Cost

/-- The canonical cost of a ratio `x > 0`: `J x = (x + 1/x)/2 - 1`. -/
noncomputable def Jcost (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

/-- Balance costs nothing: `J 1 = 0`. -/
lemma Jcost_unit0 : Jcost 1 = 0 := by
  simp [Jcost]

/-- `J` as a squared mismatch: `J x = (x - 1)² / (2 x)`. -/
lemma Jcost_eq_sq {x : ℝ} (hx : x ≠ 0) :
    Jcost x = (x - 1) ^ 2 / (2 * x) := by
  unfold Jcost
  field_simp [hx]
  ring

/-- Reciprocity: `J x = J (1/x)` for positive `x`. -/
lemma Jcost_symm {x : ℝ} (hx : 0 < x) : Jcost x = Jcost x⁻¹ := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [Jcost_eq_sq hx0, Jcost_eq_sq (inv_ne_zero hx0)]
  field_simp [hx0]
  ring

/-- `J x ≥ 0` for positive `x`. -/
lemma Jcost_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Jcost x := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [Jcost_eq_sq hx0]
  positivity

/-- `J x > 0` for positive `x ≠ 1`. -/
lemma Jcost_pos_of_ne_one (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) : 0 < Jcost x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [Jcost_eq_sq hx0]
  apply div_pos
  · have hne : (x - 1) ≠ 0 := sub_ne_zero.mpr hx1
    exact sq_pos_of_ne_zero hne
  · have h2 : (0 : ℝ) < 2 := by norm_num
    exact mul_pos h2 hx

/-- For positive `x`, `J x = 0` if and only if `x = 1`. -/
lemma Jcost_eq_zero_iff (x : ℝ) (hx : 0 < x) : Jcost x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra h1
    exact absurd h (ne_of_gt (Jcost_pos_of_ne_one x hx h1))
  · intro h
    rw [h]
    exact Jcost_unit0

/-- The composition law for `J` in direct form:
`J (x y) + J (x / y) = 2 J x + 2 J y + 2 J x J y` for positive `x`, `y`. -/
theorem dalembert_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Jcost (x * y) + Jcost (x / y) = 2 * Jcost x + 2 * Jcost y + 2 * Jcost x * Jcost y := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hxy : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hxdy : x / y ≠ 0 := div_ne_zero hx0 hy0
  simp only [Jcost_eq_sq hxy, Jcost_eq_sq hxdy, Jcost_eq_sq hx0, Jcost_eq_sq hy0]
  field_simp
  ring

end Cost
end RecognitionPhysics
