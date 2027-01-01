import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.OneCellWalk

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

noncomputable def twoStepNext (θ₀ w dt : ℝ) (prev cur : ℤ → ℂ) : ℤ → ℂ :=
  fun n => 2 * ((Real.cos θ₀ : ℂ) * cur n + ((dt ^ 2 / 2 * w : ℝ) : ℂ) * (cur (n - 1) + cur (n + 1) - 2 * cur n))
    - prev n

noncomputable def chainWave (z : ℂ) (k : ℝ) (t n : ℤ) : ℂ := z ^ t * Complex.exp ((k * n : ℝ) * Complex.I)

theorem exp_turn_sub (k : ℝ) (n : ℤ) :
    Complex.exp ((k * ((n - 1 : ℤ) : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((k * n : ℝ) * Complex.I) * Complex.exp (-(k : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_turn_add (k : ℝ) (n : ℤ) :
    Complex.exp ((k * ((n + 1 : ℤ) : ℝ) : ℝ) * Complex.I) =
      Complex.exp ((k * n : ℝ) * Complex.I) * Complex.exp ((k : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem two_cos_eq (k : ℝ) :
    Complex.exp (-(k : ℂ) * Complex.I) + Complex.exp ((k : ℂ) * Complex.I) = 2 * (Real.cos k : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have : -(k : ℂ) * Complex.I = -((k : ℂ) * Complex.I) := by ring
  rw [this]
  ring

theorem wave_solves_iff (θ₀ w dt k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (∀ t n : ℤ, chainWave z k (t + 1) n = twoStepNext θ₀ w dt (chainWave z k (t - 1)) (chainWave z k t) n) ↔
      z + z⁻¹ = 2 * ((Real.cos θ₀ : ℂ) - ((w * dt ^ 2 * (1 - Real.cos k) : ℝ) : ℂ)) := by
  have key : ∀ t n : ℤ, twoStepNext θ₀ w dt (chainWave z k (t - 1)) (chainWave z k t) n =
      chainWave z k t n * (2 * ((Real.cos θ₀ : ℂ) - ((w * dt ^ 2 * (1 - Real.cos k) : ℝ) : ℂ)) - z⁻¹) := by
    intro t n
    have h2 := two_cos_eq k
    simp only [twoStepNext, chainWave]
    rw [show n - 1 = ((n - 1 : ℤ)) from rfl, show n + 1 = ((n + 1 : ℤ)) from rfl]
    rw [exp_turn_sub, exp_turn_add, zpow_sub₀ hz, zpow_one]
    push_cast
    have : Complex.exp (-(k : ℂ) * Complex.I) = 2 * (Real.cos k : ℂ) - Complex.exp ((k : ℂ) * Complex.I) := by
      linear_combination h2
    push_cast at this
    rw [this]
    field_simp
    ring
  have hE : ∀ t n : ℤ, chainWave z k t n ≠ 0 := fun t n => by
    unfold chainWave; exact mul_ne_zero (zpow_ne_zero _ hz) (Complex.exp_ne_zero _)
  have hnext : ∀ t n : ℤ, chainWave z k (t + 1) n = chainWave z k t n * z := by
    intro t n; unfold chainWave; rw [zpow_add_one₀ hz]; ring
  constructor
  · intro h
    have h00 := h 0 0
    rw [key, hnext] at h00
    have := mul_left_cancel₀ (hE 0 0) h00
    linear_combination this
  · intro h t n
    rw [key, hnext]
    congr 1
    linear_combination h

theorem phase_over_rest {θ₀ ε lam : ℝ} (h : Real.cos (θ₀ + ε) = Real.cos θ₀ - lam) (hε : |ε| ≤ 1) :
    |Real.sin θ₀ * ε - lam| ≤ ε ^ 2 := by
  rw [Real.cos_add] at h
  have hlam : lam = Real.cos θ₀ * (1 - Real.cos ε) + Real.sin θ₀ * Real.sin ε := by linarith
  have hc1 : 1 - Real.cos ε ≤ ε ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := ε)]
  have hc0 : 0 ≤ 1 - Real.cos ε := by linarith [Real.cos_le_one ε]
  have hsb := Real.sin_bound hε
  have hε2 : |ε| ^ 2 = ε ^ 2 := sq_abs ε
  have hε3 : |ε| ^ 3 ≤ ε ^ 2 := by
    rw [← hε2]; exact pow_le_pow_of_le_one (abs_nonneg ε) hε (by norm_num)
  have hε4 : |ε| ^ 4 ≤ ε ^ 2 := by
    rw [← hε2]; exact pow_le_pow_of_le_one (abs_nonneg ε) hε (by norm_num)

  have hs : |ε - Real.sin ε| ≤ |ε| ^ 3 / 6 + |ε| ^ 4 * (5 / 96) := by
    have e : ε - Real.sin ε = -(Real.sin ε - (ε - ε ^ 3 / 6)) + ε ^ 3 / 6 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have : |ε ^ 3 / 6| = |ε| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    rw [this]
    linarith
  have hsin : |Real.sin θ₀| ≤ 1 := Real.abs_sin_le_one θ₀
  have hcos : |Real.cos θ₀| ≤ 1 := Real.abs_cos_le_one θ₀
  have e2 : Real.sin θ₀ * ε - lam = Real.sin θ₀ * (ε - Real.sin ε) - Real.cos θ₀ * (1 - Real.cos ε) := by
    rw [hlam]; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc0]
  have t1 : |Real.sin θ₀| * |ε - Real.sin ε| ≤ |ε| ^ 3 / 6 + |ε| ^ 4 * (5 / 96) :=
    (mul_le_of_le_one_left (abs_nonneg _) hsin).trans hs
  have t2 : |Real.cos θ₀| * (1 - Real.cos ε) ≤ ε ^ 2 / 2 :=
    (mul_le_of_le_one_left hc0 hcos).trans hc1
  nlinarith

theorem hopGen_wave (κ k : ℝ) (z : ℂ) (t : ℤ) :
    hopGen κ (chainWave z k t) = fun n => ((2 * κ * (1 - Real.cos k) : ℝ) : ℂ) * chainWave z k t n := by
  funext n
  have h2 := two_cos_eq k
  simp only [hopGen, chainWave]
  rw [show n - 1 = ((n - 1 : ℤ)) from rfl, show n + 1 = ((n + 1 : ℤ)) from rfl, exp_turn_sub, exp_turn_add]
  push_cast
  have : Complex.exp (-(k : ℂ) * Complex.I) = 2 * (Real.cos k : ℂ) - Complex.exp ((k : ℂ) * Complex.I) := by
    linear_combination h2
  push_cast at this
  rw [this]
  ring

theorem slow_wave_is_hop {θ₀ ε w dt ħ k : ℝ} (hs : 0 < Real.sin θ₀) (hdt : 0 < dt) (hħ : 0 < ħ)
    (h : Real.cos (θ₀ + ε) = Real.cos θ₀ - w * dt ^ 2 * (1 - Real.cos k)) (hε : |ε| ≤ 1) :
    |ħ * ε / dt - 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * (1 - Real.cos k)| ≤ ħ * ε ^ 2 / (dt * Real.sin θ₀) := by
  have hp := phase_over_rest h hε
  have e : ħ * ε / dt - 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * (1 - Real.cos k) =
      ħ / (dt * Real.sin θ₀) * (Real.sin θ₀ * ε - w * dt ^ 2 * (1 - Real.cos k)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < ħ / (dt * Real.sin θ₀))]
  calc ħ / (dt * Real.sin θ₀) * |Real.sin θ₀ * ε - w * dt ^ 2 * (1 - Real.cos k)|
      ≤ ħ / (dt * Real.sin θ₀) * ε ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ħ * ε ^ 2 / (dt * Real.sin θ₀) := by ring

end RecognitionPhysics.Derivation.Foundation.PostingSpread
