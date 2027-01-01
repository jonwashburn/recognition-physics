import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight.Formula
import RecognitionPhysics.Spectral.DFT8

namespace RecognitionPhysics.Derivation
namespace Constants
namespace GapWeight

open scoped BigOperators

open Complex
open RecognitionPhysics.Spectral

@[simp] def N_ticks : ℕ := Fintype.card (Fin 8)

@[simp] theorem N_ticks_eq : N_ticks = 8 := by
  decide

@[simp] def N_vertices : ℕ := Fintype.card (Fin 8)

@[simp] theorem N_vertices_eq : N_vertices = 8 := by
  decide

@[simp] def N_cell : ℕ := Fintype.card (Fin 8 × Fin 8)

@[simp] theorem N_cell_eq : N_cell = 64 := by

  decide

@[simp] def projectionScale : ℝ := (N_cell : ℝ)

@[simp] theorem projectionScale_eq : projectionScale = 64 := by
  simp [projectionScale, N_cell_eq]

noncomputable def phiDFTEnergyTotal : ℝ :=
  Finset.univ.sum fun k : Fin 8 => phiDFTAmplitude k

lemma phiDFTEnergyTotal_nonneg : 0 ≤ phiDFTEnergyTotal := by
  unfold phiDFTEnergyTotal
  apply Finset.sum_nonneg
  intro k _
  exact phiDFTAmplitude_nonneg k

noncomputable def w8_projected : ℝ :=
  projectionScale * (w8_dft_candidate / phiDFTEnergyTotal)

lemma w8_projected_nonneg : 0 ≤ w8_projected := by
  unfold w8_projected
  have hscale : 0 ≤ projectionScale := by simp [projectionScale]
  have hnum : 0 ≤ w8_dft_candidate := le_of_lt w8_dft_candidate_pos
  have hden : 0 ≤ phiDFTEnergyTotal := phiDFTEnergyTotal_nonneg

  by_cases hE : phiDFTEnergyTotal = 0
  · simp [hE, hnum, hscale]
  · have hdiv : 0 ≤ w8_dft_candidate / phiDFTEnergyTotal := div_nonneg hnum (le_of_lt (lt_of_le_of_ne' hden hE))
    exact mul_nonneg hscale hdiv

def diff8 (v : Fin 8 → ℂ) : Fin 8 → ℂ :=
  fun t => cyclic_shift v t - v t

noncomputable def diffEnergy8 (v : Fin 8 → ℂ) : ℝ :=
  ∑ t : Fin 8, Complex.normSq (diff8 v t)

lemma diffEnergy8_nonneg (v : Fin 8 → ℂ) : 0 ≤ diffEnergy8 v := by
  unfold diffEnergy8
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma dft8_mode_normSq_sum (k : Fin 8) :
    (∑ t : Fin 8, Complex.normSq (dft8_mode k t)) = 1 := by

  have hcol := dft8_column_orthonormal k k
  have h1 : (∑ t : Fin 8, star (dft8_entry t k) * dft8_entry t k) = (1 : ℂ) := by
    simpa using (by simpa using hcol)

  have h1' : (∑ t : Fin 8, ((Complex.normSq (dft8_entry t k) : ℝ) : ℂ)) = (1 : ℂ) := by
    simpa [Complex.normSq_eq_conj_mul_self] using h1

  have h1'' : ((∑ t : Fin 8, (Complex.normSq (dft8_entry t k) : ℝ)) : ℂ) = (1 : ℂ) := by
    simpa [Complex.ofReal_sum] using h1'

  have hreal : (∑ t : Fin 8, (Complex.normSq (dft8_entry t k) : ℝ)) = (1 : ℝ) :=
    Complex.ofReal_injective (by simpa using h1'')
  simpa [dft8_mode] using hreal

lemma diffEnergy8_mode (k : Fin 8) :
    diffEnergy8 (dft8_mode k) = Complex.normSq (omega8 ^ k.val - 1) := by
  unfold diffEnergy8 diff8

  have hshift := dft8_shift_eigenvector k

  have hpoint : ∀ t : Fin 8, cyclic_shift (dft8_mode k) t - dft8_mode k t =
      (omega8 ^ k.val - 1) * dft8_mode k t := by
    intro t
    have ht := congrArg (fun f => f t) hshift

    simp [Pi.smul_apply, smul_eq_mul] at ht

    calc
      cyclic_shift (dft8_mode k) t - dft8_mode k t
          = (omega8 ^ k.val) * dft8_mode k t - dft8_mode k t := by simpa [ht]
      _   = (omega8 ^ k.val - 1) * dft8_mode k t := by ring

  have hns : ∀ t : Fin 8, Complex.normSq (cyclic_shift (dft8_mode k) t - dft8_mode k t) =
      Complex.normSq (omega8 ^ k.val - 1) * Complex.normSq (dft8_mode k t) := by
    intro t

    simp [hpoint t, Complex.normSq_mul]
  simp_rw [hns]

  have hfac :
      (∑ t : Fin 8, Complex.normSq (omega8 ^ k.val - 1) * Complex.normSq (dft8_mode k t)) =
        Complex.normSq (omega8 ^ k.val - 1) * (∑ t : Fin 8, Complex.normSq (dft8_mode k t)) := by

    simpa using
      (Finset.mul_sum
        (s := (Finset.univ : Finset (Fin 8)))
        (f := fun t : Fin 8 => Complex.normSq (dft8_mode k t))
        (a := Complex.normSq (omega8 ^ k.val - 1))).symm
  rw [hfac, dft8_mode_normSq_sum]
  ring

end GapWeight
end Constants
end RecognitionPhysics.Derivation
