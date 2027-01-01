import RecognitionPhysics.Derivation.Foundation.HylleraasSTU

namespace RecognitionPhysics.Derivation.Foundation.HylleraasMoments

open MeasureTheory Set Real

noncomputable section

theorem gamma_nat (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), s ^ n * exp (-(κ * s)) = n.factorial / κ ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hκ
  have hG : Real.Gamma ((n + 1 : ℕ) : ℝ) = n.factorial := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  rw [show (n : ℝ) + 1 - 1 = n by ring, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    hG, Real.rpow_natCast, div_pow, one_pow] at h
  rw [show (n.factorial : ℝ) / κ ^ (n + 1) = 1 / κ ^ (n + 1) * n.factorial by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [Real.rpow_natCast]

theorem gamma_integrable (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun s : ℝ => s ^ n * exp (-(κ * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := κ)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) le_rfl hκ
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Real.rpow_natCast, neg_mul]

def tau (B : ℕ) : ℝ := (1 - (-1) ^ (B + 1)) / (B + 1)

theorem t_moment (B : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ t in Ioo (-u) u, t ^ B = tau B * u ^ (B + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    integral_pow, tau, neg_pow]
  field_simp

theorem u_moment (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioo 0 s, u ^ m = s ^ (m + 1) / (m + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs, integral_pow]
  simp

def mom (A B C : ℕ) (κ : ℝ) : ℝ :=
  tau B / (B + C + 2) * ((A + B + C + 2).factorial / κ ^ (A + B + C + 3))

theorem inner_moment (A B C : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, s ^ A * t ^ B * u ^ C * exp (-(κ * s)) =
      tau B / (B + C + 2) * (s ^ (A + B + C + 2) * exp (-(κ * s))) := by
  have hin : ∀ u ∈ Ioo (0 : ℝ) s, ∫ t in Ioo (-u) u, s ^ A * t ^ B * u ^ C * exp (-(κ * s)) =
      tau B * s ^ A * exp (-(κ * s)) * u ^ (B + C + 1) := by
    intro u hu
    have : ∀ t, s ^ A * t ^ B * u ^ C * exp (-(κ * s)) = (s ^ A * u ^ C * exp (-(κ * s))) * t ^ B :=
      fun t => by ring
    simp_rw [this]
    rw [integral_const_mul, t_moment B hu.1.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hin, integral_const_mul, u_moment _ hs]
  push_cast
  ring

theorem monomial_moment (A B C : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, s ^ A * t ^ B * u ^ C * exp (-(κ * s)) =
      mom A B C κ := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => inner_moment A B C κ (le_of_lt hs),
    integral_const_mul, gamma_nat _ hκ, mom]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasMoments
