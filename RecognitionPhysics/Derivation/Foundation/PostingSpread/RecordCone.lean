import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.TwoStepHop

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

def EmptyBeyond (ψ : ℤ → ℂ) (c r : ℤ) : Prop := ∀ n, r < |n - c| → ψ n = 0

theorem cone_step (θ₀ w dt : ℝ) {prev cur : ℤ → ℂ} {c r : ℤ} (hp : EmptyBeyond prev c (r - 1))
    (hc : EmptyBeyond cur c r) : EmptyBeyond (twoStepNext θ₀ w dt prev cur) c (r + 1) := by
  intro n hn
  have h0 : cur n = 0 := hc n (by linarith)
  have h1 : cur (n - 1) = 0 := hc (n - 1) (by
    rcases abs_cases (n - c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (n - 1 - c) with ⟨h', _⟩ | ⟨h', _⟩ <;> omega)
  have h2 : cur (n + 1) = 0 := hc (n + 1) (by
    rcases abs_cases (n - c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (n + 1 - c) with ⟨h', _⟩ | ⟨h', _⟩ <;> omega)
  have h3 : prev n = 0 := hp n (by linarith)
  simp [twoStepNext, h0, h1, h2, h3]

theorem one_cell_cone (θ₀ w dt : ℝ) (ψ : ℕ → ℤ → ℂ) (c : ℤ)
    (hrun : ∀ t, ψ (t + 2) = twoStepNext θ₀ w dt (ψ t) (ψ (t + 1)))
    (h0 : EmptyBeyond (ψ 0) c 0) (h1 : EmptyBeyond (ψ 1) c 1) : ∀ t : ℕ, EmptyBeyond (ψ t) c t := by
  have key : ∀ t : ℕ, EmptyBeyond (ψ t) c t ∧ EmptyBeyond (ψ (t + 1)) c (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      rw [hrun k]
      have := cone_step θ₀ w dt (r := (k : ℤ) + 1) (by simpa using ih.1) ih.2
      push_cast
      simpa [add_assoc] using this
  exact fun t => (key t).1

theorem cone_spread_le (ψ : ℤ → ℂ) (c t : ℤ) (ht : 0 ≤ t) (hψ : EmptyBeyond ψ c t) :
    ∑ n ∈ Finset.Icc (c - t) (c + t), ((n - c : ℤ) : ℝ) ^ 2 * ‖ψ n‖ ^ 2 ≤
      (t : ℝ) ^ 2 * ∑ n ∈ Finset.Icc (c - t) (c + t), ‖ψ n‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun n hn => ?_)
  rw [Finset.mem_Icc] at hn
  have hb : |((n - c : ℤ) : ℝ)| ≤ (t : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast (abs_le.2 ⟨by omega, by omega⟩)
  have hsq : ((n - c : ℤ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

theorem cone_outside_zero (ψ : ℤ → ℂ) (c t : ℤ) (hψ : EmptyBeyond ψ c t) (n : ℤ)
    (hn : n ∉ Finset.Icc (c - t) (c + t)) : ψ n = 0 := by
  apply hψ n
  rw [Finset.mem_Icc] at hn
  rcases abs_cases (n - c) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem walk_inside_cone {ħ w dt θ₀ : ℝ} (hħ : 0 < ħ) (hdt : 0 < dt) (hs : 0 < Real.sin θ₀) :
    Real.sqrt 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * dt / ħ ≤ 1 ↔ w * dt ^ 2 ≤ Real.sqrt 2 * Real.sin θ₀ := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have e : Real.sqrt 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * dt / ħ = w * dt ^ 2 / (Real.sqrt 2 * Real.sin θ₀) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hsq2]
    ring
  rw [e, div_le_one (by positivity)]

theorem record_cell_body_outruns_walk {ħ w dt θ₀ : ℝ} (hħ : 0 < ħ) (hdt : 0 < dt) (hs : 0 < Real.sin θ₀)
    (hlight : w * dt ^ 2 = 1) (hslow : Real.sin θ₀ < 1 / Real.sqrt 2) :
    1 < Real.sqrt 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * dt / ħ := by
  by_contra h
  push_neg at h
  have := (walk_inside_cone hħ hdt hs).1 h
  rw [hlight] at this
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ h2] at hslow
  linarith [mul_comm (Real.sin θ₀) (Real.sqrt 2)]

end RecognitionPhysics.Derivation.Foundation.PostingSpread
