import Mathlib
import RecognitionPhysics.Derivation.Constants

/-!
# Eighth roots of unity

The tick index has eight possible values. The proofs compute the
phases at zero and four and the sum over a full cycle. Relating this
phase law to a particular particle requires a physical interpretation.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace EightTick

open Real

noncomputable def phase (k : Fin 8) : ℝ := (k : ℝ) * Real.pi / 4

theorem phase_periodic : phase 0 + 2 * Real.pi = 2 * Real.pi := by
  unfold phase
  simp

def isEvenTick (k : Fin 8) : Bool := k.val % 2 = 0

def isOddTick (k : Fin 8) : Bool := k.val % 2 = 1

noncomputable def nextPhase (k : Fin 8) : Fin 8 := ⟨(k.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩

noncomputable def phaseExp (k : Fin 8) : ℂ := Complex.exp (Complex.I * phase k)

theorem phase_eighth_power_is_one (k : Fin 8) :
    (phaseExp k)^8 = 1 := by
  unfold phaseExp phase
  rw [← Complex.exp_nat_mul]

  have h : (8 : ℕ) * (Complex.I * ((k.val : ℕ) * Real.pi / 4 : ℝ)) = 2 * Real.pi * Complex.I * k.val := by
    push_cast
    ring
  simp only [] at h
  rw [show (k : ℕ) = k.val from rfl] at h ⊢
  convert Complex.exp_int_mul_two_pi_mul_I k.val using 2
  push_cast
  ring

theorem phase_4_is_minus_one : phaseExp ⟨4, by norm_num⟩ = -1 := by
  unfold phaseExp phase
  have h : Complex.I * ((4 : ℕ) * Real.pi / 4 : ℝ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

theorem phase_0_is_one : phaseExp ⟨0, by norm_num⟩ = 1 := by
  unfold phaseExp phase
  simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, Complex.ofReal_zero,
             Complex.exp_zero]

noncomputable def fundamentalFrequency : ℝ := 8 / RecognitionPhysics.Derivation.Constants.tau0

theorem spin_statistics_key :
    phaseExp ⟨4, by norm_num⟩ = -1 ∧ phaseExp ⟨0, by norm_num⟩ = 1 :=
  ⟨phase_4_is_minus_one, phase_0_is_one⟩

theorem eight_tick_generates_Z8 :
    ∀ k : Fin 8, ∃ n : ℕ, phaseExp k = (phaseExp ⟨1, by norm_num⟩)^n := by
  intro k
  use k.val
  unfold phaseExp phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem sum_8_phases_eq_zero :
    ∑ k : Fin 8, phaseExp k = 0 := by

  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

  have hζ_prim : IsPrimitiveRoot ζ 8 := by
    have h8pos : (8 : ℕ) ≠ 0 := by norm_num
    exact Complex.isPrimitiveRoot_exp 8 h8pos

  have h_phase_as_power : ∀ k : Fin 8, phaseExp k = ζ ^ (k : ℕ) := by
    intro k
    unfold phaseExp phase ζ
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

  have h_sum_eq : ∑ k : Fin 8, phaseExp k = ∑ k : Fin 8, ζ ^ (k : ℕ) := by
    congr 1
    ext k
    exact h_phase_as_power k
  rw [h_sum_eq]

  have h_geom : ∑ k : Fin 8, ζ ^ (k : ℕ) = ∑ k ∈ Finset.range 8, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [h_geom]

  exact hζ_prim.geom_sum_eq_zero (by norm_num : 1 < 8)

end EightTick
end Foundation
end RecognitionPhysics.Derivation
