import RecognitionPhysics.Derivation.Foundation.GeometricMidpoints

/-! Dyadic extrapolation from one upper bound around the balance point.
The bound uses one reference ratio and its square. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

def localCeiling (F : ℝ → ℝ) (δ M x : ℝ) : ℝ := (F (x ^ 2) + M) / 2 + δ

theorem transport_cap {F : ℝ → ℝ} {δ ρ M : ℝ} (hm : Midpoint F δ)
    (hc : Cap F ρ M) (u v : ℝ) (hv : 2 * |v - u| ≤ ρ) :
    F (Real.exp v) ≤ localCeiling F δ M (Real.exp u) := by
  have h := hm (u + u) (2 * (v - u))
  rw [show (u + u + 2 * (v - u)) / 2 = v by ring, Real.exp_add, ← sq] at h
  have hs := hc.2 (2 * (v - u)) (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; exact hv)
  unfold localCeiling
  linarith

theorem dyadic {F : ℝ → ℝ} {δ : ℝ} (hm : Midpoint F δ) (u v : ℝ) (n : ℕ) :
    2 ^ n * F (Real.exp v) ≤
    (2 ^ n - 1) * F (Real.exp u) + F (Real.exp (u + 2 ^ n * (v - u))) +
    (2 ^ n - 1) * (2 * δ) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have h := ih (2 * v - u)
    rw [show u + 2 ^ n * (2 * v - u - u) = u + 2 ^ (n+1) * (v - u) by ring] at h
    have hl := hm u (2 * v - u)
    rw [show (u + (2 * v - u)) / 2 = v by ring] at hl
    have hk := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 ^ (n+1))
    rw [pow_succ] at h hk ⊢
    linarith

theorem scaled_deviation {F : ℝ → ℝ} {δ ρ M : ℝ} (hm : Midpoint F δ)
    (hc : Cap F ρ M) (u v : ℝ) (n : ℕ) (hv : 2 * (2 ^ n * |v - u|) ≤ ρ) :
    (2 ^ n - 1) * |F (Real.exp v) - F (Real.exp u)| ≤
      localCeiling F δ M (Real.exp u) - F (Real.exp u) + (2 ^ n - 1) * (2 * δ) := by
  have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  by_cases h : F (Real.exp u) ≤ F (Real.exp v)
  · have ht := transport_cap hm hc u (u + 2 ^ n * (v - u)) (by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (zero_le_one.trans hn)]
      exact hv)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [dyadic hm u v n]
  · have ht := transport_cap hm hc u (v + 2 ^ n * (u - v)) (by
      rw [show v + 2 ^ n * (u - v) - u = (2 ^ n - 1) * (u - v) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hn), abs_sub_comm u v]
      linarith [abs_nonneg (v - u)])
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    linarith [dyadic hm v u n]

theorem local_deviation {F : ℝ → ℝ} {δ ρ M : ℝ} (hm : Midpoint F δ)
    (hc : Cap F ρ M) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {n : ℕ}
    (hn : (1 : ℝ) < 2 ^ n) (hv : 2 * (2 ^ n * |Real.log y - Real.log x|) ≤ ρ) :
    |F y - F x| ≤ 2 * δ + (localCeiling F δ M x - F x) / (2 ^ n - 1) := by
  have h := scaled_deviation hm hc _ _ n hv
  rw [Real.exp_log hx, Real.exp_log hy] at h
  rw [add_comm (2 * δ), ← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr hn)]
  linarith

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
