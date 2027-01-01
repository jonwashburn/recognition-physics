import RecognitionPhysics.Derivation.Cost.RawContactDerivative

namespace RecognitionPhysics.Cost.RawContactTail

noncomputable def rawXCurvature (s : ℝ) : ℝ :=
  2 / (Real.sqrt (s ^ 2 + 4)) ^ 3

noncomputable def rawFCurvature (s : ℝ) : ℝ :=
  (rawXCurvature s + rawXCurvature (s + 1)) / 2

theorem hasDerivAt_rawXSlope (s : ℝ) :
    HasDerivAt rawXSlope (rawXCurvature s) s := by
  have hrad : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const 4 using 1 <;> dsimp <;> ring
  have hpos : 0 < s ^ 2 + 4 := by nlinarith [sq_nonneg s]
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) := Real.sqrt_pos.2 hpos
  have hz : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
      (2 * s / (2 * Real.sqrt (s ^ 2 + 4))) s := by
    convert hrad.sqrt (ne_of_gt hpos) using 1 <;> simp
  have hd := (((hasDerivAt_id s).div hz (ne_of_gt hzpos)).const_add 1).div_const 2
  have hsq := Real.sq_sqrt hpos.le
  convert hd using 1 <;> dsimp [rawXSlope, rawXCurvature]
  field_simp [ne_of_gt hzpos]
  nlinarith [hsq]

theorem rawXCurvature_bounds (s : ℝ) :
    0 ≤ rawXCurvature s ∧ rawXCurvature s ≤ 1 / 4 := by
  have hr : (2 : ℝ) ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hc : (8 : ℝ) ≤ (Real.sqrt (s ^ 2 + 4)) ^ 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.sqrt (s ^ 2 + 4)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hr 3
  constructor
  · unfold rawXCurvature
    positivity
  · unfold rawXCurvature
    apply (div_le_iff₀ (by positivity : 0 < (Real.sqrt (s ^ 2 + 4)) ^ 3)).2
    nlinarith

theorem hasDerivAt_rawFSlope (s : ℝ) :
    HasDerivAt rawFSlope (rawFCurvature s) s := by
  have hshift : HasDerivAt (fun t : ℝ => rawXSlope (t + 1))
      (rawXCurvature (s + 1)) s := by
    convert (hasDerivAt_rawXSlope (s + 1)).comp s
      ((hasDerivAt_id s).add_const 1) using 1 <;> simp
  simpa only [rawFSlope, rawFCurvature] using
    ((hasDerivAt_rawXSlope s).add hshift).div_const 2

theorem rawFCurvature_bounds (s : ℝ) :
    0 ≤ rawFCurvature s ∧ rawFCurvature s ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := rawXCurvature_bounds s
  obtain ⟨h3, h4⟩ := rawXCurvature_bounds (s + 1)
  dsimp [rawFCurvature]
  constructor <;> linarith

theorem rawFSlope_lipschitz : LipschitzWith (1 / 4) rawFSlope := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hasDerivAt_rawFSlope s).differentiableAt)
  intro s
  rw [(hasDerivAt_rawFSlope s).deriv]
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.norm_eq_abs, abs_of_nonneg (rawFCurvature_bounds s).1] using
    (rawFCurvature_bounds s).2

theorem rawFSlope_sub_bound (s t : ℝ) :
    |rawFSlope s - rawFSlope t| ≤ (1 / 4) * |s - t| := by
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    using rawFSlope_lipschitz.dist_le_mul s t

theorem rawF_taylor_remainder (s t : ℝ) :
    |rawF (s + t) - rawF s - rawFSlope s * t| ≤ (1 / 4) * |t| ^ 2 := by
  let R : ℝ → ℝ := fun u => rawF (s + u) - rawF s - rawFSlope s * u
  have hd (u : ℝ) : HasDerivAt R (rawFSlope (s + u) - rawFSlope s) u := by
    have ha := (hasDerivAt_rawF (s + u)).comp u ((hasDerivAt_id u).const_add s)
    convert (ha.sub_const (rawF s)).sub
      ((hasDerivAt_id u).const_mul (rawFSlope s)) using 1 <;> simp [R]
  have hb (u : ℝ) (hu : u ∈ segment ℝ (0 : ℝ) t) :
      ‖rawFSlope (s + u) - rawFSlope s‖ ≤ (1 / 4) * |t| := by
    have hu' : |u| ≤ |t| := by
      simpa only [sub_zero, Real.norm_eq_abs] using norm_sub_le_of_mem_segment hu
    calc
      ‖rawFSlope (s + u) - rawFSlope s‖ =
          |rawFSlope (s + u) - rawFSlope s| := Real.norm_eq_abs _
      _ ≤ (1 / 4) * |s + u - s| := rawFSlope_sub_bound (s + u) s
      _ ≤ (1 / 4) * |t| := by simpa only [add_sub_cancel_left] using
          mul_le_mul_of_nonneg_left hu' (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb
    (left_mem_segment ℝ (0 : ℝ) t) (right_mem_segment ℝ (0 : ℝ) t)
  simpa [R, Real.norm_eq_abs, pow_two, mul_assoc] using h

end RecognitionPhysics.Cost.RawContactTail
