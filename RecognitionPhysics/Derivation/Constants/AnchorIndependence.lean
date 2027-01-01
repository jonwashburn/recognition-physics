import RecognitionPhysics.Derivation.Constants.CalibrationInvariants

namespace RecognitionPhysics.Derivation.Constants.AnchorIndependence

open Dimensions RSNativeUnits CalibrationIdentification CalibrationInvariants

noncomputable section

def determinant (d e : Dimension) : ℤ := (d.L + d.T) * e.M - (e.L + e.T) * d.M

def slope (d : Dimension) : ℝ := ↑(d.L + d.T)

def weight (d : Dimension) : ℝ := ↑d.M

theorem real_determinant (d e : Dimension) :
    (determinant d e : ℝ) = slope d * weight e - slope e * weight d := by
  simp [determinant, slope, weight]

def offset (d : Dimension) : ℝ :=
  Real.log ((299792458 : ℝ) ^ d.L * (1 / (299792458 : ℝ) ^ 2) ^ d.M)

theorem log_factor (d : Dimension) (a : ExternalCalibration) :
    Real.log (factor d a) = offset d + slope d * Real.log a.seconds_per_tick +
      weight d * Real.log a.joules_per_coh := by
  have hs := a.seconds_pos
  have he := a.joules_pos
  rw [factor_split, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow]
  rfl

def logCalibration (x y : ℝ) : ExternalCalibration :=
  calibrated (Real.exp x) (Real.exp y) (Real.exp_pos _) (Real.exp_pos _)

theorem log_factor_eq (d : Dimension) (x y : ℝ) :
    Real.log (factor d (logCalibration x y)) = offset d + slope d * x + weight d * y := by
  rw [log_factor]
  simp only [logCalibration, calibrated, Real.log_exp]

theorem positive_log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x = Real.log y) : x = y := by
  simpa only [Real.exp_log hx, Real.exp_log hy] using congrArg Real.exp h

theorem pair_injective {d e : Dimension} (h : determinant d e ≠ 0) :
    Function.Injective (fun a => (factor d a, factor e a)) := by
  have hn : (determinant d e : ℝ) ≠ 0 := by exact_mod_cast h
  intro a b hab
  obtain ⟨hd, he⟩ := Prod.mk.inj hab
  have h1 := congrArg Real.log hd
  have h2 := congrArg Real.log he
  simp only [log_factor] at h1 h2
  apply calibration_ext
  · apply positive_log_eq a.seconds_pos b.seconds_pos
    apply mul_left_cancel₀ hn
    rw [real_determinant]
    linear_combination weight e * h1 - weight d * h2
  · apply positive_log_eq a.joules_pos b.joules_pos
    apply mul_left_cancel₀ hn
    rw [real_determinant]
    linear_combination slope d * h2 - slope e * h1

theorem null_direction {p q r s : ℝ} (h : p * s - r * q = 0) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ p * x + q * y = 0 ∧ r * x + s * y = 0 := by
  by_cases hq : q = 0
  · by_cases hp : p = 0
    · by_cases hr : r = 0
      · exact ⟨1, 0, by simp [hp, hr]⟩
      · exact ⟨s, -r, Or.inr (neg_ne_zero.mpr hr), by simp [hp, hq], by ring⟩
    · exact ⟨q, -p, Or.inr (neg_ne_zero.mpr hp), by ring, by linarith⟩
  · exact ⟨q, -p, Or.inl hq, by ring, by linarith⟩

theorem pair_injective_iff (d e : Dimension) :
    Function.Injective (fun a => (factor d a, factor e a)) ↔ determinant d e ≠ 0 := by
  refine ⟨?_, pair_injective⟩
  intro hinj hz
  have hr := (real_determinant d e).symm.trans (by simp [hz] : (determinant d e : ℝ) = 0)
  obtain ⟨x, y, hxy, h1, h2⟩ := null_direction hr
  have heq : logCalibration x y = logCalibration 0 0 := by
    apply hinj
    apply Prod.ext
    · exact positive_log_eq (factor_pos d _) (factor_pos d _)
        (by rw [log_factor_eq, log_factor_eq]; linarith)
    · exact positive_log_eq (factor_pos e _) (factor_pos e _)
        (by rw [log_factor_eq, log_factor_eq]; linarith)
  have hx := congrArg (fun a => Real.log a.seconds_per_tick) heq
  have hy := congrArg (fun a => Real.log a.joules_per_coh) heq
  simp only [logCalibration, calibrated, Real.log_exp] at hx hy
  exact hxy.elim (fun h => h hx) (fun h => h hy)

theorem unique_positive_readings {d e : Dimension} (h : determinant d e ≠ 0)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃! a : ExternalCalibration, factor d a = u ∧ factor e a = v := by
  have hn : (determinant d e : ℝ) ≠ 0 := by exact_mod_cast h
  let x := ((Real.log u - offset d) * weight e - (Real.log v - offset e) * weight d) /
    (determinant d e : ℝ)
  let y := (slope d * (Real.log v - offset e) - slope e * (Real.log u - offset d)) /
    (determinant d e : ℝ)
  have h1 : factor d (logCalibration x y) = u := by
    apply positive_log_eq (factor_pos _ _) hu
    rw [log_factor_eq]
    dsimp only [x, y]
    field_simp
    rw [real_determinant]
    ring
  have h2 : factor e (logCalibration x y) = v := by
    apply positive_log_eq (factor_pos _ _) hv
    rw [log_factor_eq]
    dsimp only [x, y]
    field_simp
    rw [real_determinant]
    ring
  refine ⟨logCalibration x y, ⟨h1, h2⟩, ?_⟩
  rintro a ⟨ha, hb⟩
  exact pair_injective h (Prod.ext (ha.trans h1.symm) (hb.trans h2.symm))

theorem time_length_fail :
    ¬ Function.Injective (fun a => (factor dim_T a, factor dim_L a)) := by
  rw [pair_injective_iff]
  decide

theorem action_gravity_suffice :
    Function.Injective (fun a => (factor dim_hbar a, factor dim_G a)) := by
  rw [pair_injective_iff]
  decide

end

end RecognitionPhysics.Derivation.Constants.AnchorIndependence
