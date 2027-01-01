import RecognitionPhysics.Derivation.Cost.RawContactSlopeControl

namespace RecognitionPhysics.Cost.RawContactTail

noncomputable def rawXThird (s : ℝ) : ℝ :=
  -6 * s / (Real.sqrt (s ^ 2 + 4)) ^ 5

noncomputable def rawFThird (s : ℝ) : ℝ :=
  (rawXThird s + rawXThird (s + 1)) / 2

theorem hasDerivAt_rawXCurvature (s : ℝ) :
    HasDerivAt rawXCurvature (rawXThird s) s := by
  have hrad : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const 4 using 1 <;> dsimp <;> ring
  have hpos : 0 < s ^ 2 + 4 := by nlinarith [sq_nonneg s]
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 hpos
  have hz : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
      (2 * s / (2 * Real.sqrt (s ^ 2 + 4))) s := by
    convert hrad.sqrt (ne_of_gt hpos) using 1 <;> simp
  have hd := (hasDerivAt_const s (2 : ℝ)).div (hz.pow 3)
    (pow_ne_zero 3 (ne_of_gt hzpos))
  convert hd using 1 <;> dsimp [rawXCurvature, rawXThird]
  field_simp [ne_of_gt hzpos]
  ring

theorem rawXThird_abs_le (s : ℝ) : |rawXThird s| ≤ 3 / 8 := by
  let r := Real.sqrt (s ^ 2 + 4)
  have hr : (2 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hs : |s| ≤ r := by
    calc
      |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hr4 : (16 : ℝ) ≤ r ^ 4 := by
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr 4
  have hr5 : 16 * r ≤ r ^ 5 := by
    calc
      16 * r ≤ r ^ 4 * r := mul_le_mul_of_nonneg_right hr4 hrpos.le
      _ = r ^ 5 := by ring
  change |-6 * s / r ^ 5| ≤ 3 / 8
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hrpos.le 5)]
  rw [show |(-6 : ℝ)| = 6 by norm_num]
  apply (div_le_iff₀ (pow_pos hrpos 5)).mpr
  nlinarith

theorem hasDerivAt_rawFCurvature (s : ℝ) :
    HasDerivAt rawFCurvature (rawFThird s) s := by
  have hshift : HasDerivAt (fun t : ℝ => rawXCurvature (t + 1))
      (rawXThird (s + 1)) s := by
    convert (hasDerivAt_rawXCurvature (s + 1)).comp s
      ((hasDerivAt_id s).add_const 1) using 1 <;> simp
  simpa only [rawFCurvature, rawFThird] using
    ((hasDerivAt_rawXCurvature s).add hshift).div_const 2

theorem rawFThird_abs_le (s : ℝ) : |rawFThird s| ≤ 3 / 8 := by
  unfold rawFThird
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans (by linarith [rawXThird_abs_le s, rawXThird_abs_le (s + 1)])

theorem rawFCurvature_lipschitz : LipschitzWith (3 / 8) rawFCurvature := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_rawFCurvature s).differentiableAt)
  intro s
  rw [(hasDerivAt_rawFCurvature s).deriv]
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, NNReal.coe_div, NNReal.coe_ofNat,
    Real.norm_eq_abs] using rawFThird_abs_le s

theorem rawFCurvature_sub_bound (s t : ℝ) :
    |rawFCurvature s - rawFCurvature t| ≤ (3 / 8) * |s - t| := by
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat] using
    rawFCurvature_lipschitz.dist_le_mul s t

theorem rawFSlope_taylor_remainder (s t : ℝ) :
    |rawFSlope (s + t) - rawFSlope s - rawFCurvature s * t| ≤
      (3 / 8) * |t| ^ 2 := by
  let R : ℝ → ℝ := fun u => rawFSlope (s + u) - rawFSlope s - rawFCurvature s * u
  have hd (u : ℝ) : HasDerivAt R (rawFCurvature (s + u) - rawFCurvature s) u := by
    have ha := (hasDerivAt_rawFSlope (s + u)).comp u ((hasDerivAt_id u).const_add s)
    convert (ha.sub_const (rawFSlope s)).sub
      ((hasDerivAt_id u).const_mul (rawFCurvature s)) using 1 <;> simp [R]
  have hb (u : ℝ) (hu : u ∈ segment ℝ (0 : ℝ) t) :
      ‖rawFCurvature (s + u) - rawFCurvature s‖ ≤ (3 / 8) * |t| := by
    have hu' : |u| ≤ |t| := by
      simpa only [sub_zero, Real.norm_eq_abs] using norm_sub_le_of_mem_segment hu
    calc
      ‖rawFCurvature (s + u) - rawFCurvature s‖ =
          |rawFCurvature (s + u) - rawFCurvature s| := Real.norm_eq_abs _
      _ ≤ (3 / 8) * |s + u - s| := rawFCurvature_sub_bound (s + u) s
      _ ≤ (3 / 8) * |t| := by
        simpa only [add_sub_cancel_left] using
          mul_le_mul_of_nonneg_left hu' (by norm_num : (0 : ℝ) ≤ 3 / 8)
  have h := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb
    (left_mem_segment ℝ (0 : ℝ) t) (right_mem_segment ℝ (0 : ℝ) t)
  simpa [R, Real.norm_eq_abs, pow_two, mul_assoc] using h

end RecognitionPhysics.Cost.RawContactTail
