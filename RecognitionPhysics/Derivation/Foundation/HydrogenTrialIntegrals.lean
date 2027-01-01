import RecognitionPhysics.Derivation.Foundation.HydrogenTrial

namespace RecognitionPhysics.Derivation.Foundation.HydrogenTrialIntegrals

open MeasureTheory AtomicForms HydrogenTrial Metric Set intervalIntegral

noncomputable section

def Kc : ℝ := 3 * (volume : Measure (Space 3)).real (ball 0 1)

theorem Kc_pos : 0 < Kc := by
  unfold Kc
  have h : 0 < (volume : Measure (Space 3)).real (ball 0 1) := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume 0 one_pos).ne'
    · exact measure_ball_lt_top.ne
  positivity

theorem radial (f : ℝ → ℝ) :
    ∫ x : Space 3, f ‖x‖ = Kc * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  rw [integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, Kc]
  push_cast
  ring

theorem Ioi_to_interval {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hF : ∀ y, R < y → F y = 0) :
    ∫ y in Ioi (0 : ℝ), F y = ∫ y in (0 : ℝ)..R, F y := by
  rw [intervalIntegral.integral_of_le hR.le]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro y hy
  exact hF y (by simp only [mem_diff, mem_Ioi, mem_Ioc, not_and, not_le] at hy; exact hy.2 hy.1)

theorem profile_eq {R y : ℝ} (hy : y ≤ R) :
    max 0 (Real.exp (-y) - Real.exp (-R)) = Real.exp (-y) - Real.exp (-R) := by
  apply max_eq_right
  have : Real.exp (-R) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem profile_zero {R y : ℝ} (hy : R ≤ y) : max 0 (Real.exp (-y) - Real.exp (-R)) = 0 := by
  apply max_eq_left
  have : Real.exp (-y) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem interval_congr {F G : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : ∀ y, 0 < y → y ≤ R → F y = G y) :
    ∫ y in (0 : ℝ)..R, F y = ∫ y in (0 : ℝ)..R, G y := by
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  exact h y hy.1 hy.2

theorem norm_trial {R : ℝ} (hR : 0 < R) :
    ∫ x, trial R x ^ 2 = Kc * ∫ y in (0 : ℝ)..R, y ^ 2 * (Real.exp (-y) - Real.exp (-R)) ^ 2 := by
  have := radial (fun y => max 0 (Real.exp (-y) - Real.exp (-R)) ^ 2)
  simp only [trial] at this ⊢
  rw [this, Ioi_to_interval hR (fun y hy => by rw [profile_zero hy.le]; ring)]
  congr 1
  exact interval_congr hR fun y _ hy => by rw [profile_eq hy]

theorem pot_trial {R : ℝ} (hR : 0 < R) :
    ∫ x, trial R x ^ 2 / ‖x‖ = Kc * ∫ y in (0 : ℝ)..R, y * (Real.exp (-y) - Real.exp (-R)) ^ 2 := by
  have := radial (fun y => max 0 (Real.exp (-y) - Real.exp (-R)) ^ 2 / y)
  simp only [trial] at this ⊢
  rw [this, Ioi_to_interval hR (fun y hy => by rw [profile_zero hy.le]; ring)]
  congr 1
  apply interval_congr hR
  intro y hy0 hy
  rw [profile_eq hy]
  field_simp

def kinProfile (R y : ℝ) : ℝ := if y ≤ R then Real.exp (-2 * y) else 0

theorem kin_trial {R : ℝ} (hR : 0 < R) :
    ∫ x, kineticDensity (trial R) x = Kc * ∫ y in (0 : ℝ)..R, y ^ 2 * Real.exp (-2 * y) := by
  have hae : (fun x => kineticDensity (trial R) x) =ᵐ[volume] fun x => kinProfile R ‖x‖ := by
    have h0 : ∀ᵐ x ∂(volume : Measure (Space 3)), x ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
    have hS : ∀ᵐ x ∂(volume : Measure (Space 3)), x ∉ sphere (0 : Space 3) R :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume 0 R)
    filter_upwards [h0, hS] with x hx hxS
    have hne : ‖x‖ ≠ R := by
      intro h; apply hxS; simp [h]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [kinetic_trial_inside hx hlt]
      simp [kinProfile, hlt.le]
    · rw [kinetic_trial_outside hgt]
      simp [kinProfile, not_le.mpr hgt]
  rw [integral_congr_ae hae, radial (kinProfile R),
    Ioi_to_interval hR (fun y hy => by simp [kinProfile, not_le.mpr hy])]
  congr 1
  exact interval_congr hR fun y _ hy => by simp [kinProfile, hy]

theorem integral_of_antideriv {F f : ℝ → ℝ} {R : ℝ} (hF : ∀ y, HasDerivAt F (f y) y)
    (hf : Continuous f) : ∫ y in (0 : ℝ)..R, f y = F R - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
    (hf.intervalIntegrable 0 R)

theorem hasDerivAt_expNeg2 (y : ℝ) : HasDerivAt (fun y => Real.exp (-2 * y)) (-2 * Real.exp (-2 * y)) y := by
  have h := ((hasDerivAt_id' y).const_mul (-2 : ℝ)).exp
  convert h using 1
  ring

theorem hasDerivAt_expNeg (y : ℝ) : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y := by
  have h := (hasDerivAt_id' y).neg.exp
  convert h using 1
  simp

theorem IT_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y ^ 2 * Real.exp (-2 * y) =
      1 / 4 - Real.exp (-2 * R) * (R ^ 2 / 2 + R / 2 + 1 / 4) := by
  have hF : ∀ y, HasDerivAt (fun y => -(Real.exp (-2 * y) * (y ^ 2 / 2 + y / 2 + 1 / 4)))
      (y ^ 2 * Real.exp (-2 * y)) y := by
    intro y
    have h := ((hasDerivAt_expNeg2 y).mul
      ((((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_id' y).div_const 2)).add_const
        (1 / 4))).neg
    convert h using 1
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [integral_of_antideriv hF (by fun_prop)]
  simp
  ring

theorem IT1_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y * Real.exp (-2 * y) = 1 / 4 - Real.exp (-2 * R) * (R / 2 + 1 / 4) := by
  have hF : ∀ y, HasDerivAt (fun y => -(Real.exp (-2 * y) * (y / 2 + 1 / 4)))
      (y * Real.exp (-2 * y)) y := by
    intro y
    have h := ((hasDerivAt_expNeg2 y).mul (((hasDerivAt_id' y).div_const 2).add_const (1 / 4))).neg
    convert h using 1
    ring
  rw [integral_of_antideriv hF (by fun_prop)]
  simp
  ring

theorem J2_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y ^ 2 * Real.exp (-y) = 2 - Real.exp (-R) * (R ^ 2 + 2 * R + 2) := by
  have hF : ∀ y, HasDerivAt (fun y => -(Real.exp (-y) * (y ^ 2 + 2 * y + 2)))
      (y ^ 2 * Real.exp (-y)) y := by
    intro y
    have h := ((hasDerivAt_expNeg y).mul
      (((hasDerivAt_pow 2 y).add ((hasDerivAt_id' y).const_mul (2 : ℝ))).add_const 2)).neg
    convert h using 1
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [integral_of_antideriv hF (by fun_prop)]
  simp
  ring

theorem J1_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y * Real.exp (-y) = 1 - Real.exp (-R) * (R + 1) := by
  have hF : ∀ y, HasDerivAt (fun y => -(Real.exp (-y) * (y + 1))) (y * Real.exp (-y)) y := by
    intro y
    have h := ((hasDerivAt_expNeg y).mul ((hasDerivAt_id' y).add_const 1)).neg
    convert h using 1
    ring
  rw [integral_of_antideriv hF (by fun_prop)]
  simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.HydrogenTrialIntegrals
