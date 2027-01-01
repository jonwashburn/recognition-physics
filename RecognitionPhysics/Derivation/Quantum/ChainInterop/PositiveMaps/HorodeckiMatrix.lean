import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def horodeckiIndex (p : Fin 2 × Fin 4) : ℕ := p.1.val * 4 + p.2.val

def horodeckiVector (k : Fin 5) (p : Fin 2 × Fin 4) : ℂ :=
  if k.val = 3 then
    (if horodeckiIndex p = 4 then 2 else if horodeckiIndex p = 7 then 1 else 0)
  else if k.val = 4 then (if horodeckiIndex p = 3 then 1 else 0)
  else if horodeckiIndex p = k.val ∨ horodeckiIndex p = k.val + 5 then 1 else 0

def horodeckiWeight (k : Fin 5) : ℝ := if k.val = 3 then 1 else 3

def horodeckiTwoFour : Bipartite (Fin 2) (Fin 4) :=
  (1 / 26 : ℝ) • ∑ k : Fin 5, horodeckiWeight k • pure (horodeckiVector k)

def horodeckiReflectedVector (k : Fin 5) (p : Fin 2 × Fin 4) : ℂ :=
  horodeckiVector k (p.1, Fin.rev p.2)

theorem horodeckiTwoFour_partialTranspose :
    partialTranspose horodeckiTwoFour =
      (1 / 26 : ℝ) • ∑ k : Fin 5,
        horodeckiWeight k • pure (horodeckiReflectedVector k) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.ext_iff, partialTranspose, horodeckiTwoFour,
      horodeckiVector, horodeckiReflectedVector, horodeckiWeight,
      horodeckiIndex, pure, Matrix.vecMulVec_apply, Matrix.sum_apply,
      Fin.sum_univ_succ, Fin.rev]

theorem horodeckiTwoFour_PPT : PPT horodeckiTwoFour := by
  have hw (k : Fin 5) : 0 ≤ horodeckiWeight k := by
    unfold horodeckiWeight
    split <;> norm_num
  constructor
  · exact (Matrix.posSemidef_sum _ (fun k _ =>
      (pure_positive (horodeckiVector k)).smul (hw k))).smul (by norm_num)
  · rw [horodeckiTwoFour_partialTranspose]
    exact (Matrix.posSemidef_sum _ (fun k _ =>
      (pure_positive (horodeckiReflectedVector k)).smul (hw k))).smul (by norm_num)

theorem horodeckiTwoFour_trace : Matrix.trace horodeckiTwoFour = 1 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [Fin.ext_iff, horodeckiTwoFour, horodeckiVector, horodeckiWeight,
    horodeckiIndex, pure, Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_succ]

def horodeckiKernel (k : Fin 3) (p : Fin 2 × Fin 4) : ℂ :=
  if k.val = 0 then
    (if horodeckiIndex p = 0 then 1 else if horodeckiIndex p = 5 then -1 else 0)
  else if k.val = 1 then
    (if horodeckiIndex p = 1 then 1 else if horodeckiIndex p = 6 then -1 else 0)
  else if horodeckiIndex p = 2 then -2
    else if horodeckiIndex p = 4 then -1 else if horodeckiIndex p = 7 then 2 else 0

def horodeckiReflectedKernel (k : Fin 3) (p : Fin 2 × Fin 4) : ℂ :=
  horodeckiKernel k (p.1, Fin.rev p.2)

theorem horodeckiTwoFour_kernel (k : Fin 3) :
    horodeckiTwoFour *ᵥ horodeckiKernel k = 0 := by
  ext ⟨i,j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num [Fin.ext_iff, horodeckiTwoFour, horodeckiVector, horodeckiKernel,
      horodeckiWeight, horodeckiIndex, pure, Matrix.vecMulVec_apply,
      Matrix.sum_apply, Fin.sum_univ_succ]

theorem horodeckiTwoFour_partialTranspose_kernel (k : Fin 3) :
    partialTranspose horodeckiTwoFour *ᵥ horodeckiReflectedKernel k = 0 := by
  rw [horodeckiTwoFour_partialTranspose]
  ext ⟨i,j⟩
  fin_cases k <;> fin_cases i <;> fin_cases j
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num [Fin.ext_iff, horodeckiReflectedVector, horodeckiReflectedKernel,
      horodeckiVector, horodeckiKernel, horodeckiWeight, horodeckiIndex, pure,
      Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_succ, Fin.rev]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
