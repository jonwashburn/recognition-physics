import RecognitionPhysics.Derivation.Constants.KDisplay

namespace RecognitionPhysics.Derivation.Constants.DisplayAgreement

open RSUnits

noncomputable section

theorem display_constant_pos : 0 < K_gate_ratio :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (Real.log_pos one_lt_phi))

theorem display_formulas (u : RSUnits) :
    tau_rec_display u = K_gate_ratio * u.tau0 ∧
    lambda_kin_display u = K_gate_ratio * u.ell0 := by
  unfold tau_rec_display lambda_kin_display K_gate_ratio
  constructor <;> ring

theorem tolerance_reduces (u : RSUnits) (x y : ℝ) :
    K_gate_tolerance u x y = Real.sqrt ((x / u.tau0) ^ 2 + (y / u.ell0) ^ 2) := by
  have hk := display_constant_pos
  have hc (s z : ℝ) : K_gate_ratio * (s / (K_gate_ratio * z)) = s / z := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hk.ne.symm]
  unfold K_gate_tolerance
  dsimp only
  apply (sq_eq_sq₀ (mul_nonneg hk.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    (display_formulas u).1, (display_formulas u).2, mul_add, ← mul_pow, ← mul_pow, hc, hc]

theorem check_iff_speed_residual (u : RSUnits) (ht : u.tau0 ≠ 0) (hl : u.ell0 ≠ 0)
    (t l δ : ℝ) :
    K_gate_check t l u δ ↔ |u.c * t - l| < δ * |u.ell0| := by
  have h : t / u.tau0 = u.c * t / u.ell0 := by
    rw [div_eq_div_iff ht hl, ← u.c_ell0_tau0]
    ring
  unfold K_gate_check
  dsimp only
  rw [h, ← sub_div, abs_div, div_lt_iff₀ (abs_pos.mpr hl)]

theorem arbitrary_common_ratio (u : RSUnits) (ht : u.tau0 ≠ 0) (hl : u.ell0 ≠ 0)
    (r δ : ℝ) : K_gate_check (r * u.tau0) (r * u.ell0) u δ ↔ 0 < δ := by
  simp [K_gate_check, mul_div_cancel_right₀ _ ht, mul_div_cancel_right₀ _ hl]

theorem no_absolute_bound (u : RSUnits) (ht : u.tau0 ≠ 0) (hl : u.ell0 ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ t l : ℝ, K_gate_check t l u δ ∧
      B < |t / u.tau0 - K_gate_ratio| ∧ B < |l / u.ell0 - K_gate_ratio| := by
  let r := K_gate_ratio + |B| + 1
  have hr : B < |r - K_gate_ratio| := by
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold r
    linarith [le_abs_self B]
  refine ⟨r * u.tau0, r * u.ell0, (arbitrary_common_ratio u ht hl r δ).mpr hδ, ?_⟩
  rw [mul_div_cancel_right₀ _ ht, mul_div_cancel_right₀ _ hl]
  exact ⟨hr, hr⟩

theorem zero_uncertainty_never_passes (u : RSUnits) (t l : ℝ) :
    ¬ K_gate_check t l u (K_gate_tolerance u 0 0) := by
  simp [tolerance_reduces, K_gate_check]

def Coherent (m : KGateMeasurement) : Prop :=
  m.K_from_tau = m.tau_rec_measured / m.units.tau0 ∧
  m.K_from_lambda = m.lambda_kin_measured / m.units.ell0

theorem validation_iff (m : KGateMeasurement) (hm : Coherent m)
    (ht : m.units.tau0 ≠ 0) (hl : m.units.ell0 ≠ 0) :
    validateKGate m ↔
      |m.units.c * m.tau_rec_measured - m.lambda_kin_measured| <
        Real.sqrt ((m.sigma_tau / m.units.tau0) ^ 2 + (m.sigma_lambda / m.units.ell0) ^ 2) *
          |m.units.ell0| := by
  rw [← tolerance_reduces, ← check_iff_speed_residual m.units ht hl]
  unfold validateKGate K_gate_check
  rw [hm.1, hm.2]

theorem anchored_bound (u : RSUnits) {t l δ B : ℝ} (h : K_gate_check t l u δ)
    (ht : |t / u.tau0 - K_gate_ratio| ≤ B) :
    |l / u.ell0 - K_gate_ratio| < δ + B := by
  have h1 : |l / u.ell0 - t / u.tau0| < δ := by
    rw [abs_sub_comm]
    exact h
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le h1 ht)

end

end RecognitionPhysics.Derivation.Constants.DisplayAgreement
