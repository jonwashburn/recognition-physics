import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set

noncomputable section

def ppTerm (d : ℝ) (n : ℕ) (κ : ℝ) : ℝ := κ ^ 2 * Real.exp (-((2 * d * ((n : ℝ) + 1)) * κ)) / ((n : ℝ) + 1)

theorem pp_series (d κ : ℝ) (hd : 0 < d) (hκ : 0 < κ) :
    HasSum (fun n : ℕ => ppTerm d n κ) (-(κ ^ 2 * Real.log (1 - Real.exp (-(2 * κ * d))))) := by
  have hx0 : 0 < Real.exp (-(2 * κ * d)) := Real.exp_pos _
  have hx1 : Real.exp (-(2 * κ * d)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * κ * d) < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-(2 * κ * d)))
    (by rw [abs_of_pos hx0]; exact hx1)).mul_left (κ ^ 2)
  rw [show κ ^ 2 * -Real.log (1 - Real.exp (-(2 * κ * d))) = -(κ ^ 2 * Real.log (1 - Real.exp (-(2 * κ * d)))) by ring] at h
  refine h.congr_fun (fun n => ?_)
  unfold ppTerm
  have e : Real.exp (-(2 * κ * d)) ^ (n + 1) = Real.exp (-((2 * d * ((n : ℝ) + 1)) * κ)) := by
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  rw [e]
  ring

theorem pp_term_nonneg (d : ℝ) (n : ℕ) (κ : ℝ) : 0 ≤ ppTerm d n κ := by
  unfold ppTerm
  positivity

theorem pp_term_integral (d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∫ κ in Ioi (0 : ℝ), ppTerm d n κ = 1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4) := by
  have hr : 0 < 2 * d * ((n : ℝ) + 1) := by positivity
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 2 * d * ((n : ℝ) + 1)) (by norm_num) hr
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h2 : ∫ κ in Ioi (0 : ℝ), ppTerm d n κ =
      (∫ t in Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-((2 * d * ((n : ℝ) + 1)) * t))) / ((n : ℝ) + 1) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun κ _ => ?_)
    unfold ppTerm
    rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  rw [h2, hg, hG, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

theorem pp_term_integrable (d : ℝ) (hd : 0 < d) (n : ℕ) : IntegrableOn (ppTerm d n) (Ioi (0 : ℝ)) := by
  by_contra h
  have h0 := integral_undef h
  rw [pp_term_integral d hd n] at h0
  have : 0 < 1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4) := by positivity
  linarith

theorem pp_zeta : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 4)) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  exact h

theorem round_trip_integral (d : ℝ) (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - Real.exp (-(2 * κ * d))) = -(Real.pi ^ 4 / (360 * d ^ 3)) := by
  have h1 : ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - Real.exp (-(2 * κ * d))) =
      ∫ κ in Ioi (0 : ℝ), -(∑' n : ℕ, ppTerm d n κ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun κ hκ => ?_)
    rw [(pp_series d κ hd hκ).tsum_eq]
    ring
  have hsum : Summable (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖ppTerm d n κ‖) := by
    have e : (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖ppTerm d n κ‖) = fun n : ℕ => (1 / (4 * d ^ 3)) * (1 / (((n : ℝ) + 1) ^ 4)) := by
      funext n
      rw [show (∫ κ in Ioi (0 : ℝ), ‖ppTerm d n κ‖) = ∫ κ in Ioi (0 : ℝ), ppTerm d n κ from
        setIntegral_congr_fun measurableSet_Ioi (fun κ _ => Real.norm_of_nonneg (pp_term_nonneg d n κ)),
        pp_term_integral d hd n]
      field_simp
    rw [e]
    exact (pp_zeta.mul_left (1 / (4 * d ^ 3))).summable
  have h2 := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun n => pp_term_integrable d hd n) hsum
  have h3 : ∑' n : ℕ, ∫ κ in Ioi (0 : ℝ), ppTerm d n κ = Real.pi ^ 4 / (360 * d ^ 3) := by
    have e : (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ppTerm d n κ) = fun n : ℕ => (1 / (4 * d ^ 3)) * (1 / (((n : ℝ) + 1) ^ 4)) := by
      funext n
      rw [pp_term_integral d hd n]
      field_simp
    rw [e, (pp_zeta.mul_left (1 / (4 * d ^ 3))).tsum_eq]
    field_simp
    ring
  rw [h1, integral_neg, ← h2, h3]

def plateEnergy (d : ℝ) : ℝ := 1 / (2 * Real.pi ^ 2) * ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - Real.exp (-(2 * κ * d)))

theorem plate_energy (d : ℝ) (hd : 0 < d) : plateEnergy d = -(Real.pi ^ 2 / (720 * d ^ 3)) := by
  unfold plateEnergy
  rw [round_trip_integral d hd]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem plate_pull (d : ℝ) (hd : 0 < d) : HasDerivAt plateEnergy (Real.pi ^ 2 / (240 * d ^ 4)) d := by
  have hc : HasDerivAt (fun x : ℝ => -(Real.pi ^ 2 / 720) * (x ^ 3)⁻¹) (Real.pi ^ 2 / (240 * d ^ 4)) d := by
    have h := ((hasDerivAt_pow 3 d).inv (by positivity)).const_mul (-(Real.pi ^ 2 / 720))
    convert h using 1
    field_simp
    ring
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd] with x hx
  rw [plate_energy x hx]
  field_simp

theorem no_pull_without_postings (d : ℝ) :
    ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - 0 * Real.exp (-(2 * κ * d))) = 0 := by
  simp

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
