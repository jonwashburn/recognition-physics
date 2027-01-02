import RecognitionPhysics.Derivation.Constants.ExitCalibration

/-!
# A weight restriction from the largest central transition

Here r is the full exit probability, x the largest first neighbor factor
and y the smallest factor beyond that neighbor. All factors are in units
of the central factor. No equality of transition rates is presumed.
-/

namespace RecognitionPhysics.Derivation.Constants.EdgeLoad
noncomputable section

theorem cutoff {r S x B y : ℝ} (hr : 0.879 ≤ r) (hu : r < 1)
    (hy : 0 ≤ y) (hS : (1 - r) * S = r) (hx : S ≤ 6 * x)
    (hB : 5 * y ≤ B) (hk : phi * ((1 - r) * x) * (x + 1 + B) ≤ 1) :
    (1 - r) * y * (y + S) < 0.374 := by
  have hr0 : 0 < r := by linarith
  have ht := sub_pos.mpr hu
  have hx0 : r ≤ 6 * ((1 - r) * x) := by
    linarith [mul_le_mul_of_nonneg_left hx ht.le]
  have hx1 : 1.21 ≤ x := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_left h ht]
  have hp : 1.618 < phi := by linarith [PhiLadder.phi_bracket_tight.1]
  have hs : 0 < x + 1 + B := by linarith
  have ht0 : 0 < (1 - r) * x := by linarith
  have hm : 1.618 * r ≤ 6 * (phi * ((1 - r) * x)) := by
    linarith [mul_le_mul_of_nonneg_left hx0 (by norm_num : (0:ℝ) ≤ 1.618),
      mul_lt_mul_of_pos_right hp ht0]
  have hlim : r * (x + 1 + B) ≤ 3.71 := by
    linarith [mul_le_mul_of_nonneg_right hm hs.le]
  have hry : r * y < 0.354 := by
    linarith [mul_le_mul_of_nonneg_left hB hr0.le,
      mul_le_mul_of_nonneg_left hx1 hr0.le]
  have hy1 : y < 0.403 := by
    linarith [mul_le_mul_of_nonneg_right hr hy]
  have hyy : y * y < 0.403 * 0.403 :=
    mul_self_lt_mul_self hy hy1
  have hb : (1 - r) * (y * y) < 0.121 * (0.403 * 0.403) := by
    linarith [mul_lt_mul_of_pos_left hyy ht]
  linarith [show (1 - r) * S * y = r * y by rw [hS]]

end
end RecognitionPhysics.Derivation.Constants.EdgeLoad

