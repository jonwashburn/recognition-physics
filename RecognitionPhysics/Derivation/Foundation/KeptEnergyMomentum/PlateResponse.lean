import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.PlatePull

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology

noncomputable section

def prTerm (ρ d : ℝ) (n : ℕ) (κ : ℝ) : ℝ := ρ ^ (n + 1) * ppTerm d n κ

theorem pr_series (ρ d κ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hκ : 0 < κ) :
    HasSum (fun n : ℕ => prTerm ρ d n κ) (-(κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d))))) := by
  have hx0 : 0 < Real.exp (-(2 * κ * d)) := Real.exp_pos _
  have hx1 : Real.exp (-(2 * κ * d)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * κ * d) < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  have hy0 : 0 ≤ ρ * Real.exp (-(2 * κ * d)) := by positivity
  have hy1 : ρ * Real.exp (-(2 * κ * d)) < 1 := by nlinarith
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := ρ * Real.exp (-(2 * κ * d)))
    (by rw [abs_of_nonneg hy0]; exact hy1)).mul_left (κ ^ 2)
  rw [show κ ^ 2 * -Real.log (1 - ρ * Real.exp (-(2 * κ * d))) =
    -(κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d)))) by ring] at h
  refine h.congr_fun (fun n => ?_)
  unfold prTerm ppTerm
  have e : Real.exp (-(2 * κ * d)) ^ (n + 1) = Real.exp (-((2 * d * ((n : ℝ) + 1)) * κ)) := by
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  rw [mul_pow, e]
  ring

theorem pr_term_integral (ρ d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∫ κ in Ioi (0 : ℝ), prTerm ρ d n κ = ρ ^ (n + 1) * (1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4)) := by
  unfold prTerm
  rw [integral_const_mul, pp_term_integral d hd n]

theorem response_integral (ρ d : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d))) =
      -(1 / (4 * d ^ 3) * ∑' n : ℕ, ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4) := by
  have h1 : ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d))) =
      ∫ κ in Ioi (0 : ℝ), -(∑' n : ℕ, prTerm ρ d n κ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun κ hκ => ?_)
    rw [(pr_series ρ d κ hρ0 hρ1 hd hκ).tsum_eq]
    ring
  have hnn : ∀ n κ, 0 ≤ prTerm ρ d n κ := fun n κ => mul_nonneg (pow_nonneg hρ0 _) (pp_term_nonneg d n κ)
  have hint : ∀ n : ℕ, IntegrableOn (prTerm ρ d n) (Ioi (0 : ℝ)) := fun n =>
    (pp_term_integrable d hd n).const_mul (ρ ^ (n + 1))
  have hsumS : Summable (fun n : ℕ => ρ ^ (n + 1) * (1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((pp_zeta.mul_left (1 / (4 * d ^ 3))).summable)
    have hp : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hq : 0 ≤ 1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4) := by positivity
    calc ρ ^ (n + 1) * (1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4)) ≤ 1 * (1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp hq
      _ = 1 / (4 * d ^ 3) * (1 / ((n : ℝ) + 1) ^ 4) := by field_simp
  have hsum : Summable (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖prTerm ρ d n κ‖) := by
    have e : (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖prTerm ρ d n κ‖) =
        fun n : ℕ => ρ ^ (n + 1) * (1 / (4 * d ^ 3 * ((n : ℝ) + 1) ^ 4)) := by
      funext n
      rw [show (∫ κ in Ioi (0 : ℝ), ‖prTerm ρ d n κ‖) = ∫ κ in Ioi (0 : ℝ), prTerm ρ d n κ from
        setIntegral_congr_fun measurableSet_Ioi (fun κ _ => Real.norm_of_nonneg (hnn n κ)),
        pr_term_integral ρ d hd n]
    rw [e]
    exact hsumS
  have h2 := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hint hsum
  have h3 : ∑' n : ℕ, ∫ κ in Ioi (0 : ℝ), prTerm ρ d n κ = 1 / (4 * d ^ 3) * ∑' n : ℕ, ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4 := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    rw [pr_term_integral ρ d hd n]
    field_simp
  rw [h1, integral_neg, ← h2, h3]

theorem response_zero (d : ℝ) :
    ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - 0 * Real.exp (-(2 * κ * d))) = 0 := by
  simp

theorem response_sum_summable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Summable (fun n : ℕ => ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) pp_zeta.summable
  have hp : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hq : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
  rw [div_le_div_iff₀ hq hq]
  nlinarith

theorem response_sum_bounds (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ ≤ ∑' n : ℕ, ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4 ∧
      ∑' n : ℕ, ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4 ≤ ρ * (Real.pi ^ 4 / 90) ∧
      ∑' n : ℕ, ρ ^ (n + 1) / ((n : ℝ) + 1) ^ 4 ≤ ρ + ρ ^ 2 * (Real.pi ^ 4 / 90) := by
  have hs := response_sum_summable ρ hρ0 hρ1
  refine ⟨?_, ?_, ?_⟩
  · have := hs.le_tsum 0 (fun j _ => by positivity)
    simpa using this
  · rw [← (pp_zeta.mul_left ρ).tsum_eq]
    refine hs.tsum_le_tsum (fun n => ?_) (pp_zeta.mul_left ρ).summable
    have hp : ρ ^ (n + 1) ≤ ρ := pow_le_of_le_one hρ0 hρ1 (by omega)
    have hq : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hp hq.le
  · rw [hs.tsum_eq_zero_add]
    have hs1 : Summable (fun n : ℕ => ρ ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 4) :=
      (summable_nat_add_iff 1).2 hs
    have hle : ∑' n : ℕ, ρ ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ ρ ^ 2 * (Real.pi ^ 4 / 90) := by
      rw [← (pp_zeta.mul_left (ρ ^ 2)).tsum_eq]
      refine hs1.tsum_le_tsum (fun n => ?_) (pp_zeta.mul_left (ρ ^ 2)).summable
      have hp : ρ ^ (n + 1 + 1) ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
      have hq : ((n : ℝ) + 1) ^ 4 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 4 := by
        push_cast
        gcongr
        linarith
      have hq0 : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
      rw [mul_one_div]
      calc ρ ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ ρ ^ (n + 1 + 1) / ((n : ℝ) + 1) ^ 4 :=
            div_le_div_of_nonneg_left (by positivity) hq0 hq
        _ ≤ ρ ^ 2 / ((n : ℝ) + 1) ^ 4 := div_le_div_of_nonneg_right hp hq0.le
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, pow_one]
    linarith

theorem response_bounds (ρ d : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) :
    -(ρ * (Real.pi ^ 4 / (360 * d ^ 3))) ≤ ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d))) ∧
      ∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d))) ≤ -(ρ / (4 * d ^ 3)) := by
  rw [response_integral ρ d hρ0 hρ1 hd]
  obtain ⟨h1, h2, -⟩ := response_sum_bounds ρ hρ0 hρ1
  have hc : 0 < 1 / (4 * d ^ 3) := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left h2 hc.le
    have e : 1 / (4 * d ^ 3) * (ρ * (Real.pi ^ 4 / 90)) = ρ * (Real.pi ^ 4 / (360 * d ^ 3)) := by
      field_simp
      ring
    linarith
  · have := mul_le_mul_of_nonneg_left h1 hc.le
    have e : 1 / (4 * d ^ 3) * ρ = ρ / (4 * d ^ 3) := by ring
    linarith

theorem response_weak (d : ℝ) (hd : 0 < d) :
    Tendsto (fun ρ : ℝ => (∫ κ in Ioi (0 : ℝ), κ ^ 2 * Real.log (1 - ρ * Real.exp (-(2 * κ * d)))) / ρ) (𝓝[>] 0)
      (𝓝 (-(1 / (4 * d ^ 3)))) := by
  have hlo : Tendsto (fun ρ : ℝ => -(1 / (4 * d ^ 3)) * (1 + ρ * (Real.pi ^ 4 / 90))) (𝓝[>] 0) (𝓝 (-(1 / (4 * d ^ 3)))) := by
    have h : Continuous (fun ρ : ℝ => -(1 / (4 * d ^ 3)) * (1 + ρ * (Real.pi ^ 4 / 90))) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hhi : Tendsto (fun _ : ℝ => -(1 / (4 * d ^ 3))) (𝓝[>] 0) (𝓝 (-(1 / (4 * d ^ 3)))) := tendsto_const_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with ρ hρ
    obtain ⟨-, -, h3⟩ := response_sum_bounds ρ hρ.1.le hρ.2
    rw [response_integral ρ d hρ.1.le hρ.2 hd, le_div_iff₀ hρ.1]
    have hc : 0 < 1 / (4 * d ^ 3) := by positivity
    have := mul_le_mul_of_nonneg_left h3 hc.le
    nlinarith
  · filter_upwards [hev] with ρ hρ
    obtain ⟨h1, -, -⟩ := response_sum_bounds ρ hρ.1.le hρ.2
    rw [response_integral ρ d hρ.1.le hρ.2 hd, div_le_iff₀ hρ.1]
    have hc : 0 < 1 / (4 * d ^ 3) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
