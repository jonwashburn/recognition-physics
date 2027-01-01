import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

theorem real_kept_recognition_is_one {p : ℝ} (hp : |p| = 1) : p ^ 2 = 1 := by
  rw [← sq_abs, hp, one_pow]

theorem real_kept_steps_fix_every_recognition (u : ℕ → ℝ) (hmul : ∀ m n, u (m + n) = u m * u n)
    (hkeep : ∀ n, |u n| = 1) (n : ℕ) : u (2 * n) = 1 := by
  have h : u (2 * n) = u n ^ 2 := by rw [two_mul, hmul, sq]
  rw [h]
  exact real_kept_recognition_is_one (hkeep n)

theorem real_composing_kept_step_is_one (u : ℝ → ℝ) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hkeep : ∀ t, |u t| = 1) (t : ℝ) : u t = 1 := by
  have hsq : u t = u (t / 2) ^ 2 := by rw [sq, ← hmul, add_halves]
  have hnn : 0 ≤ u t := by rw [hsq]; positivity
  have := hkeep t
  rw [abs_of_nonneg hnn] at this
  exact this

theorem turn_keeps_the_count (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

theorem turn_changes_the_recognition (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_recognition_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = 1 ↔ ∃ n : ℤ, θ = n * Real.pi := by
  rw [turn_changes_the_recognition, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

end RecognitionPhysics.Derivation.Quantum.OpenPosting
