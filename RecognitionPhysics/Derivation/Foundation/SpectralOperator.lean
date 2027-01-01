import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Foundation.RecognitionOperator

open scoped BigOperators

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace RecognitionHamiltonian

open RecognitionPhysics.Derivation.Constants
open RecognitionPhysics.Spectral

noncomputable section

def spectralOperator (weights : Fin 8 → ℂ) : Signal8 →ₗ[ℂ] Signal8 where
  toFun := fun f => fun t =>
    Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients f k * dft8_entry t k)
  map_add' := by
    intro f g
    ext t
    calc
      Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients (f + g) k * dft8_entry t k)
          = Finset.univ.sum (fun k : Fin 8 =>
              weights k * (dft_coefficients f k + dft_coefficients g k) * dft8_entry t k) := by
                apply Finset.sum_congr rfl
                intro k _hk
                rw [dft_coefficients_add]
      _ = Finset.univ.sum (fun k : Fin 8 =>
            (weights k * dft_coefficients f k * dft8_entry t k) +
            (weights k * dft_coefficients g k * dft8_entry t k)) := by
              apply Finset.sum_congr rfl
              intro k _hk
              ring
      _ = Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients f k * dft8_entry t k) +
            Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients g k * dft8_entry t k) := by
              rw [Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    ext t
    calc
      Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients (a • f) k * dft8_entry t k)
          = Finset.univ.sum (fun k : Fin 8 =>
              weights k * (a * dft_coefficients f k) * dft8_entry t k) := by
                apply Finset.sum_congr rfl
                intro k _hk
                rw [dft_coefficients_smul]
      _ = Finset.univ.sum (fun k : Fin 8 =>
            a * (weights k * dft_coefficients f k * dft8_entry t k)) := by
              apply Finset.sum_congr rfl
              intro k _hk
              ring
      _ = a * Finset.univ.sum (fun k : Fin 8 =>
            weights k * dft_coefficients f k * dft8_entry t k) := by
              rw [Finset.mul_sum]

@[simp] lemma spectralOperator_apply (weights : Fin 8 → ℂ) (f : Signal8) (t : Fin 8) :
    spectralOperator weights f t =
      Finset.univ.sum (fun k : Fin 8 => weights k * dft_coefficients f k * dft8_entry t k) :=
  rfl

lemma spectralOperator_mode (weights : Fin 8 → ℂ) (k : Fin 8) :
    spectralOperator weights (dft8_mode k) = weights k • dft8_mode k := by
  ext t
  rw [spectralOperator_apply, Finset.sum_eq_single k]
  · simp [dft_coefficients_mode, dft8_mode]
  · intro j _hj hne
    simp [dft_coefficients_mode, hne]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

def quarterTurnBeatWeight (k : Fin 8) : ℂ :=
  if k ∈ quarterTurnModes then omega8 ^ k.val else 1

def quarterTurnBeat : Signal8 →ₗ[ℂ] Signal8 :=
  spectralOperator quarterTurnBeatWeight

theorem quarterTurnBeat_eq_shift_on_quarterTurnCore {f : Signal8} (hf : f ∈ quarterTurnCore) :
    quarterTurnBeat f = cyclic_shift f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro m hm
    rcases hm with ⟨k, hkodd, rfl⟩
    have hk : k ∈ quarterTurnModes := (mem_quarterTurnModes k).2 hkodd
    calc
      quarterTurnBeat (dft8_mode k) = quarterTurnBeatWeight k • dft8_mode k := by
        simpa [quarterTurnBeat] using spectralOperator_mode (weights := quarterTurnBeatWeight) k
      _ = cyclic_shift (dft8_mode k) := by
        rw [dft8_shift_eigenvector]
        simp [quarterTurnBeatWeight, hk]
  · exact map_zero quarterTurnBeat
  · intro x y _hx _hy hpx hpy
    calc
      quarterTurnBeat (x + y) = quarterTurnBeat x + quarterTurnBeat y := by
        exact map_add quarterTurnBeat x y
      _ = cyclic_shift x + cyclic_shift y := by rw [hpx, hpy]
      _ = cyclic_shift (x + y) := by
            ext t
            simp [cyclic_shift]
  · intro a x _hx hpx
    calc
      quarterTurnBeat (a • x) = a • quarterTurnBeat x := by
        exact map_smul quarterTurnBeat a x
      _ = a • cyclic_shift x := by rw [hpx]
      _ = cyclic_shift (a • x) := by
            ext t
            simp [cyclic_shift]

def principalQuarterTurnPhase (k : Fin 8) : ℝ :=
  if k = (1 : Fin 8) then -(Real.pi / 4)
  else if k = (3 : Fin 8) then -(3 * Real.pi / 4)
  else if k = (5 : Fin 8) then 3 * Real.pi / 4
  else if k = (7 : Fin 8) then Real.pi / 4
  else 0

def quarterTurnHamiltonianEigenvalue (k : Fin 8) : ℝ :=
  -(hbar / tau0) * principalQuarterTurnPhase k

def quarterTurnHamiltonian : Signal8 →ₗ[ℂ] Signal8 :=
  spectralOperator (fun k => (quarterTurnHamiltonianEigenvalue k : ℂ))

lemma quarterTurnHamiltonian_mode (k : Fin 8) :
    quarterTurnHamiltonian (dft8_mode k) =
      ((quarterTurnHamiltonianEigenvalue k : ℂ) • dft8_mode k) := by
  simpa [quarterTurnHamiltonian] using
    spectralOperator_mode (weights := fun j => (quarterTurnHamiltonianEigenvalue j : ℂ)) k

theorem quarterTurnHamiltonian_mem_quarterTurnCore {f : Signal8} (hf : f ∈ quarterTurnCore) :
    quarterTurnHamiltonian f ∈ quarterTurnCore := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro m hm
    rcases hm with ⟨k, hkodd, rfl⟩
    rw [quarterTurnHamiltonian_mode]
    exact Submodule.smul_mem quarterTurnCore _ (Submodule.subset_span ⟨k, hkodd, rfl⟩)
  · rw [map_zero]
    exact quarterTurnCore.zero_mem
  · intro x y _hx _hy hpx hpy
    rw [map_add]
    exact quarterTurnCore.add_mem hpx hpy
  · intro a x _hx hpx
    rw [map_smul]
    exact quarterTurnCore.smul_mem a hpx

end

end RecognitionHamiltonian
end Foundation
end RecognitionPhysics.Derivation
