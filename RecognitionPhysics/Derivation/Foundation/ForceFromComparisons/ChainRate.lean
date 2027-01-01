import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem chain_mode_iff (E w2 t : ℝ) :
    -Real.exp (-E * (t - 1)) + (2 + w2) * Real.exp (-E * t) - Real.exp (-E * (t + 1)) = 0 ↔
      2 * Real.cosh E = 2 + w2 := by
  have h1 : Real.exp (-E * (t - 1)) = Real.exp (-E * t) * Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-E * (t + 1)) = Real.exp (-E * t) * Real.exp (-E) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, Real.cosh_eq]
  have hp := Real.exp_pos (-E * t)
  constructor
  · intro h
    have h' : Real.exp (-E * t) * (2 + w2 - (Real.exp E + Real.exp (-E))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hp.ne'
    · linarith
  · intro h
    linear_combination (-(Real.exp (-E * t))) * h

theorem rest_shifts_the_chain_rate (Ec El dt lk μ : ℝ) (hc : 2 * Real.cosh Ec = 2 + dt ^ 2 * (lk + μ))
    (hl : 2 * Real.cosh El = 2 + dt ^ 2 * lk) : 2 * Real.cosh Ec = 2 * Real.cosh El + dt ^ 2 * μ := by
  rw [hc, hl]
  ring

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
