import Mathlib

namespace RecognitionPhysics.Cost.RawContactTail

noncomputable def rawX (s : ℝ) : ℝ :=
  (s + Real.sqrt (s ^ 2 + 4)) / 2

noncomputable def rawF (s : ℝ) : ℝ :=
  (rawX s + rawX (s + 1)) / 2

theorem rawX_nonneg (s : ℝ) : 0 ≤ rawX s := by
  have hroot : -s ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  dsimp [rawX]
  linarith

theorem rawX_le_one_of_nonpos {s : ℝ} (hs : s ≤ 0) : rawX s ≤ 1 := by
  have hz : Real.sqrt (s ^ 2 + 4) ≤ 2 - s := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  dsimp [rawX]
  linarith

theorem rawX_le_add_one_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    rawX s ≤ s + 1 := by
  have hz : Real.sqrt (s ^ 2 + 4) ≤ s + 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  dsimp [rawX]
  linarith

theorem neg_mul_rawX_le_two {s : ℝ} (_hs : s ≤ 0) :
    (-s) * rawX s ≤ 2 := by
  have hrad : 0 ≤ s ^ 2 + 4 := by nlinarith [sq_nonneg s]
  have hsq := Real.sq_sqrt hrad
  have hz := Real.sqrt_nonneg (s ^ 2 + 4)
  have hroot : -s ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hprod := mul_le_mul_of_nonneg_right hroot hz
  dsimp [rawX]
  nlinarith

theorem rawF_nonneg (s : ℝ) : 0 ≤ rawF s := by
  exact div_nonneg (add_nonneg (rawX_nonneg s) (rawX_nonneg (s + 1)))
    (by norm_num)

theorem rawF_shift_identity (s : ℝ) :
    rawF s = s + 1 / 2 + rawF (-s - 1) := by
  have h1 : rawX (-s) = rawX s - s := by
    simp only [rawX]
    rw [show (-s) ^ 2 + 4 = s ^ 2 + 4 by ring]
    ring
  have h2 : rawX (-s - 1) = rawX (s + 1) - (s + 1) := by
    simp only [rawX]
    rw [show (-s - 1) ^ 2 + 4 = (s + 1) ^ 2 + 4 by ring]
    ring
  dsimp only [rawF]
  rw [show -s - 1 + 1 = -s by ring, h2, h1]
  ring

theorem rawF_bound {q y : ℝ} (hq : (4 : ℝ) ≤ q) :
    0 ≤ rawF (y - q) ∧ rawF (y - q) ≤ 16 * (1 + y ^ 2) / q := by
  have hqpos : 0 < q := by linarith
  refine ⟨rawF_nonneg _, ?_⟩
  apply (le_div_iff₀ hqpos).mpr
  by_cases hlow : y ≤ q / 2
  · have hs : y - q ≤ 0 := by linarith
    have ht : y - q + 1 ≤ 0 := by linarith
    have hhalf : q / 2 ≤ -(y - q) := by linarith
    have hquarter : q / 4 ≤ -(y - q + 1) := by linarith
    have hm1 := mul_le_mul_of_nonneg_right hhalf (rawX_nonneg (y - q))
    have hm2 := mul_le_mul_of_nonneg_right hquarter (rawX_nonneg (y - q + 1))
    have hx1 : q * rawX (y - q) ≤ 4 := by
      nlinarith [neg_mul_rawX_le_two hs]
    have hx2 : q * rawX (y - q + 1) ≤ 8 := by
      nlinarith [neg_mul_rawX_le_two ht]
    have hF : q * rawF (y - q) ≤ 6 := by
      dsimp only [rawF]
      nlinarith
    nlinarith [sq_nonneg y]
  · have hhigh : q / 2 < y := lt_of_not_ge hlow
    have hy2 : 2 < y := by linarith
    have hx1 : rawX (y - q) ≤ y + 1 := by
      rcases le_total 0 (y - q) with hs | hs
      · exact (rawX_le_add_one_of_nonneg hs).trans (by linarith)
      · exact (rawX_le_one_of_nonpos hs).trans (by linarith)
    have hx2 : rawX (y - q + 1) ≤ y + 2 := by
      rcases le_total 0 (y - q + 1) with hs | hs
      · exact (rawX_le_add_one_of_nonneg hs).trans (by linarith)
      · exact (rawX_le_one_of_nonpos hs).trans (by linarith)
    have hF : rawF (y - q) ≤ y + 2 := by
      dsimp only [rawF]
      linarith
    have hqle : q ≤ 2 * y := by linarith
    have hqF := mul_le_mul_of_nonneg_left hF hqpos.le
    have hprod := mul_le_mul_of_nonneg_right hqle (show 0 ≤ y + 2 by linarith)
    have hpoly : 2 * y * (y + 2) ≤ 16 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (y - 1)]
    nlinarith

theorem rawPositiveRemainder_bound {q Y : ℝ} (hq : (4 : ℝ) ≤ q) :
    0 ≤ rawF (Y + q) - (Y + q + 1 / 2) ∧
      rawF (Y + q) - (Y + q + 1 / 2) ≤ 16 * (1 + Y ^ 2) / q := by
  have hid : rawF (Y + q) - (Y + q + 1 / 2) = rawF (-Y - (q + 1)) := by
    have h := rawF_shift_identity (Y + q)
    rw [show -(Y + q) - 1 = -Y - (q + 1) by ring] at h
    linarith
  rw [hid]
  have hmain := rawF_bound (q := q + 1) (y := -Y) (by linarith : (4 : ℝ) ≤ q + 1)
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  rw [neg_sq]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end RecognitionPhysics.Cost.RawContactTail
