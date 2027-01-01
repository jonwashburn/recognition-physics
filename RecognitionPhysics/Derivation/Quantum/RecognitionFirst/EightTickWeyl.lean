import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace RecognitionFirst

open scoped Real
open Complex

noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

def shift (ψ : ZMod 8 → ℂ) : ZMod 8 → ℂ := fun k => ψ (k - 1)

noncomputable def clock (ψ : ZMod 8 → ℂ) : ZMod 8 → ℂ := fun k => omega ^ (k.val) * ψ k

theorem omega_pow_eight : omega ^ 8 = 1 := by
  have h : omega ^ 8 = Complex.exp (2 * Real.pi * Complex.I) := by
    rw [omega, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have hsq : omega ^ 4 = 1 := by rw [h]; ring
  have hpi : omega ^ 4 = -1 := by
    have : omega ^ 4 = Complex.exp (Real.pi * Complex.I) := by
      rw [omega, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  rw [hpi] at hsq
  norm_num at hsq

theorem eightTick_weyl (ψ : ZMod 8 → ℂ) (k : ZMod 8) :
    clock (shift ψ) k = omega * shift (clock ψ) k := by
  have hval : ∀ j : ZMod 8,
      j.val = (j - 1).val + 1 ∨ (j.val = 0 ∧ (j - 1).val = 7) := by decide
  have e : omega ^ (k.val) = omega ^ ((k - 1).val + 1) := by
    rcases hval k with h | ⟨h0, h7⟩
    · rw [h]
    · rw [h0, h7, pow_zero]; exact omega_pow_eight.symm
  simp only [clock, shift]
  rw [e]
  simp [pow_succ, mul_comm, mul_assoc, mul_left_comm]

theorem canonical_noncommutativity :
    ∃ ψ : ZMod 8 → ℂ, clock (shift ψ) ≠ shift (clock ψ) := by
  refine ⟨fun _ => 1, fun h => omega_ne_one ?_⟩
  have h1 := congrFun h 1
  simp only [clock, shift, mul_one] at h1
  rw [show ZMod.val (1 : ZMod 8) = 1 by decide, pow_one,
      show ((1 : ZMod 8) - 1).val = 0 by decide, pow_zero] at h1
  exact h1

end RecognitionFirst
end Quantum
end RecognitionPhysics.Derivation
