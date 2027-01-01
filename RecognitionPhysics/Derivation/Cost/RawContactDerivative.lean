import RecognitionPhysics.Cost.RawContactTail

namespace RecognitionPhysics.Cost.RawContactTail

noncomputable def rawXSlope (s : ℝ) : ℝ :=
  (1 + s / Real.sqrt (s ^ 2 + 4)) / 2

noncomputable def rawFSlope (s : ℝ) : ℝ :=
  (rawXSlope s + rawXSlope (s + 1)) / 2

theorem rawXSlope_nonneg (s : ℝ) : 0 ≤ rawXSlope s := by
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hneg : -Real.sqrt (s ^ 2 + 4) ≤ s := by
    have h : -s ≤ Real.sqrt (s ^ 2 + 4) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
    linarith
  have hlo : -1 ≤ s / Real.sqrt (s ^ 2 + 4) := by
    apply (le_div_iff₀ hzpos).2
    nlinarith
  dsimp [rawXSlope]
  nlinarith

theorem rawXSlope_le_one (s : ℝ) : rawXSlope s ≤ 1 := by
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hpos : s ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hhi : s / Real.sqrt (s ^ 2 + 4) ≤ 1 := by
    apply (div_le_iff₀ hzpos).2
    nlinarith
  dsimp [rawXSlope]
  nlinarith

theorem rawFSlope_nonneg (s : ℝ) : 0 ≤ rawFSlope s := by
  change 0 ≤ (rawXSlope s + rawXSlope (s + 1)) / 2
  exact div_nonneg
    (add_nonneg (rawXSlope_nonneg s) (rawXSlope_nonneg (s + 1)))
    (by norm_num)

theorem rawFSlope_le_one (s : ℝ) : rawFSlope s ≤ 1 := by
  change (rawXSlope s + rawXSlope (s + 1)) / 2 ≤ 1
  nlinarith [rawXSlope_le_one s, rawXSlope_le_one (s + 1)]

theorem rawXSlope_le_inv_sq {s : ℝ} (hs : s < 0) :
    rawXSlope s ≤ 1 / s ^ 2 := by
  have hrad : 0 ≤ s ^ 2 + 4 := by
    nlinarith [sq_nonneg s]
  have hsq : (Real.sqrt (s ^ 2 + 4)) ^ 2 = s ^ 2 + 4 :=
    Real.sq_sqrt hrad
  have hzpos : 0 < Real.sqrt (s ^ 2 + 4) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hroot : -s ≤ Real.sqrt (s ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg s])
  have hzspos : 0 < Real.sqrt (s ^ 2 + 4) - s := by
    linarith
  have hden :
      2 * s ^ 2 ≤
        Real.sqrt (s ^ 2 + 4) *
          (Real.sqrt (s ^ 2 + 4) - s) := by
    have hsum :
        2 * (-s) ≤ Real.sqrt (s ^ 2 + 4) - s := by
      linarith
    have hmul := mul_le_mul hroot hsum
      (by linarith : 0 ≤ 2 * (-s))
      (by positivity : 0 ≤ Real.sqrt (s ^ 2 + 4))
    nlinarith [hmul]
  have hid :
      rawXSlope s =
        2 / (Real.sqrt (s ^ 2 + 4) *
          (Real.sqrt (s ^ 2 + 4) - s)) := by
    dsimp [rawXSlope]
    field_simp [ne_of_gt hzpos, ne_of_gt hzspos]
    nlinarith [hsq]
  have hsquare_pos : 0 < s ^ 2 := by
    nlinarith [sq_pos_of_pos (show 0 < -s by linarith)]
  calc
    rawXSlope s =
        2 / (Real.sqrt (s ^ 2 + 4) *
          (Real.sqrt (s ^ 2 + 4) - s)) := hid
    _ ≤ 2 / (2 * s ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num)
        (by nlinarith [hsquare_pos]) hden
    _ = 1 / s ^ 2 := by
      field_simp [ne_of_gt hsquare_pos]

theorem rawXSlope_le_four_div_sq {q Y : ℝ}
    (hq : (4 : ℝ) ≤ q) (hY : Y ≤ q / 2 - 1) :
    rawXSlope (Y - q) ≤ 4 / q ^ 2 := by
  have hqpos : 0 < q := by linarith
  have hs : Y - q < 0 := by linarith
  have hhalf : q / 2 ≤ -(Y - q) := by linarith
  have hsq :
      (q / 2) ^ 2 ≤ (Y - q) ^ 2 := by
    have hmul :
        (q / 2) * (q / 2) ≤
          (-(Y - q)) * (-(Y - q)) :=
      mul_le_mul hhalf hhalf (by positivity) (by linarith)
    nlinarith [hmul]
  have hqhalfpos : 0 < (q / 2) ^ 2 := by positivity
  have hdiv :
      1 / (Y - q) ^ 2 ≤ 1 / (q / 2) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hqhalfpos hsq
  calc
    rawXSlope (Y - q) ≤ 1 / (Y - q) ^ 2 :=
      rawXSlope_le_inv_sq hs
    _ ≤ 1 / (q / 2) ^ 2 := hdiv
    _ = 4 / q ^ 2 := by
      field_simp [ne_of_gt hqpos]
      ring

theorem rawXSlope_le_four_div_sq_shift {q Y : ℝ}
    (hq : (4 : ℝ) ≤ q) (hY : Y ≤ q / 2 - 1) :
    rawXSlope (Y - q + 1) ≤ 4 / q ^ 2 := by
  have hqpos : 0 < q := by linarith
  have hs : Y - q + 1 < 0 := by linarith
  have hhalf : q / 2 ≤ -(Y - q + 1) := by linarith
  have hsq :
      (q / 2) ^ 2 ≤ (Y - q + 1) ^ 2 := by
    have hmul :
        (q / 2) * (q / 2) ≤
          (-(Y - q + 1)) * (-(Y - q + 1)) :=
      mul_le_mul hhalf hhalf (by positivity) (by linarith)
    nlinarith [hmul]
  have hqhalfpos : 0 < (q / 2) ^ 2 := by positivity
  have hdiv :
      1 / (Y - q + 1) ^ 2 ≤ 1 / (q / 2) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hqhalfpos hsq
  calc
    rawXSlope (Y - q + 1) ≤ 1 / (Y - q + 1) ^ 2 :=
      rawXSlope_le_inv_sq hs
    _ ≤ 1 / (q / 2) ^ 2 := hdiv
    _ = 4 / q ^ 2 := by
      field_simp [ne_of_gt hqpos]
      ring

theorem rawFSlope_q_bound {q Y : ℝ} (hq : (4 : ℝ) ≤ q) :
    q * rawFSlope (Y - q) ≤ 2 * (1 + |Y|) := by
  have hqpos : 0 < q := by linarith
  by_cases hlow : Y ≤ q / 2 - 1
  · have h₁ := rawXSlope_le_four_div_sq hq hlow
    have h₂ := rawXSlope_le_four_div_sq_shift hq hlow
    have hF : rawFSlope (Y - q) ≤ 4 / q ^ 2 := by
      change (rawXSlope (Y - q) + rawXSlope (Y - q + 1)) / 2
        ≤ 4 / q ^ 2
      nlinarith
    have htail : q * (4 / q ^ 2) ≤ 1 := by
      field_simp [ne_of_gt hqpos]
      nlinarith
    have hmul :
        q * rawFSlope (Y - q) ≤ q * (4 / q ^ 2) :=
      mul_le_mul_of_nonneg_left hF hqpos.le
    nlinarith [hmul, htail, abs_nonneg Y]
  · have hhigh : q / 2 - 1 < Y := lt_of_not_ge hlow
    have hypos : 0 < Y := by linarith
    have hqle : q ≤ 2 * (1 + |Y|) := by
      rw [abs_of_pos hypos]
      linarith
    have hmul :
        q * rawFSlope (Y - q) ≤ q := by
      simpa using mul_le_mul_of_nonneg_left
        (rawFSlope_le_one (Y - q)) hqpos.le
    nlinarith

theorem hasDerivAt_rawX (s : ℝ) :
    HasDerivAt rawX (rawXSlope s) s := by
  have hrad :
      HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * s) s := by
    convert ((hasDerivAt_id s).pow 2).add_const 4 using 1 <;> dsimp <;> ring
  have hne : s ^ 2 + 4 ≠ 0 := by
    nlinarith [sq_nonneg s]
  have hz :
      HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
        (2 * s / (2 * Real.sqrt (s ^ 2 + 4))) s := by
    convert hrad.sqrt hne using 1 <;> simp
  have hsum := (hasDerivAt_id s).add hz
  have hdiv := hsum.div_const 2
  have hz0 : Real.sqrt (s ^ 2 + 4) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by nlinarith [sq_nonneg s]))
  convert hdiv using 1 <;> dsimp [rawX, rawXSlope] <;> field_simp [hz0] <;> ring

theorem hasDerivAt_rawF (s : ℝ) :
    HasDerivAt rawF (rawFSlope s) s := by
  have hshift :
      HasDerivAt (fun t : ℝ => rawX (t + 1))
        (rawXSlope (s + 1)) s := by
    have harg := (hasDerivAt_id s).add_const 1
    convert (hasDerivAt_rawX (s + 1)).comp s harg using 1 <;> simp
  have hsum := (hasDerivAt_rawX s).add hshift
  have hdiv := hsum.div_const 2
  convert hdiv using 1 <;> simp [rawF, rawFSlope]

end RecognitionPhysics.Cost.RawContactTail
