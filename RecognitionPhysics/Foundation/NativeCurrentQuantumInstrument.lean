import Mathlib

namespace RecognitionPhysics.Foundation.NativeCurrentQuantumInstrument

open Matrix Kronecker
open scoped BigOperators ComplexOrder

noncomputable section

set_option maxHeartbeats 2000000

section InstrumentAlgebra

variable {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
variable [DecidableEq A] [DecidableEq B] [DecidableEq J]

def instrumentEvent (K : J → Matrix B A ℂ) (S : Finset J)
    (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  ∑ j ∈ S, K j * ρ * (K j)ᴴ

theorem instrumentEvent_empty (K : J → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    instrumentEvent K ∅ ρ = 0 := by
  simp only [instrumentEvent, Finset.sum_empty]

theorem instrumentEvent_union (K : J → Matrix B A ℂ) (ρ : Matrix A A ℂ)
    (S T : Finset J) (h : Disjoint S T) :
    instrumentEvent K (S ∪ T) ρ = instrumentEvent K S ρ + instrumentEvent K T ρ :=
  Finset.sum_union h

theorem instrumentEvent_positive (K : J → Matrix B A ℂ) (S : Finset J)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) : (instrumentEvent K S ρ).PosSemidef :=
  Matrix.posSemidef_sum S (fun j _ => hρ.mul_mul_conjTranspose_same (K j))

theorem instrumentEvent_trace_total (K : J → Matrix B A ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (ρ : Matrix A A ℂ) :
    Matrix.trace (instrumentEvent K Finset.univ ρ) = Matrix.trace ρ := by
  simp only [instrumentEvent, Matrix.trace_sum]
  have ht : (∑ j, Matrix.trace (K j * ρ * (K j)ᴴ)) =
      ∑ j, Matrix.trace ((K j)ᴴ * K j * ρ) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Matrix.trace_mul_cycle (K j) ρ (K j)ᴴ
  rw [ht]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]

theorem instrumentEvent_trace_nonnegative (K : J → Matrix B A ℂ) (S : Finset J)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (Matrix.trace (instrumentEvent K S ρ)).re := by
  exact (Complex.nonneg_iff.mp (instrumentEvent_positive K S hρ).trace_nonneg).1

theorem instrumentEvent_trace_le_total (K : J → Matrix B A ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (S : Finset J)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    (Matrix.trace (instrumentEvent K S ρ)).re ≤ (Matrix.trace ρ).re := by
  rw [← instrumentEvent_trace_total K hK ρ]
  simp only [instrumentEvent, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
  intro j hj hjs
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (K j)).trace_nonneg).1

def withReference (K : J → Matrix B A ℂ) (R : Type*) [Fintype R] [DecidableEq R]
    (j : J) : Matrix (B × R) (A × R) ℂ := K j ⊗ₖ (1 : Matrix R R ℂ)

theorem instrumentEvent_completely_positive (K : J → Matrix B A ℂ) (S : Finset J)
    (R : Type*) [Fintype R] [DecidableEq R] {ρ : Matrix (A × R) (A × R) ℂ}
    (hρ : ρ.PosSemidef) : (instrumentEvent (withReference K R) S ρ).PosSemidef :=
  instrumentEvent_positive _ _ hρ

theorem withReference_complete (K : J → Matrix B A ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1)
    (R : Type*) [Fintype R] [DecidableEq R] :
    ∑ j, (withReference K R j)ᴴ * withReference K R j = 1 := by
  simp only [withReference, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hs : (∑ j, ((K j)ᴴ * K j) ⊗ₖ (1 : Matrix R R ℂ)) =
      (∑ j, (K j)ᴴ * K j) ⊗ₖ (1 : Matrix R R ℂ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hs, hK, Matrix.one_kronecker_one]

theorem sequential_complete {C L : Type*} [Fintype C] [Fintype L]
    [DecidableEq C] [DecidableEq L]
    (K : J → Matrix B A ℂ) (Q : L → Matrix C B ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (hQ : ∑ l, (Q l)ᴴ * Q l = 1) :
    (∑ p : J × L, (Q p.2 * K p.1)ᴴ * (Q p.2 * K p.1)) = 1 := by
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul]
  have term (j : J) :
      (∑ l, ((K j)ᴴ * (Q l)ᴴ) * (Q l * K j)) = (K j)ᴴ * K j := by
    simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q _)ᴴ (Q _) (K j)]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, hQ, Matrix.one_mul]
  simp_rw [term]
  exact hK

theorem parallel_complete {C D L : Type*} [Fintype C] [Fintype D] [Fintype L]
    [DecidableEq C] [DecidableEq D] [DecidableEq L]
    (K : J → Matrix B A ℂ) (Q : L → Matrix D C ℂ)
    (hK : ∑ j, (K j)ᴴ * K j = 1) (hQ : ∑ l, (Q l)ᴴ * Q l = 1) :
    (∑ p : J × L, (K p.1 ⊗ₖ Q p.2)ᴴ * (K p.1 ⊗ₖ Q p.2)) = 1 := by
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  have hs : (∑ j, ∑ l, ((K j)ᴴ * K j) ⊗ₖ ((Q l)ᴴ * Q l)) =
      (∑ j, (K j)ᴴ * K j) ⊗ₖ (∑ l, (Q l)ᴴ * Q l) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hs, hK, hQ, Matrix.one_kronecker_one]

def pureMatrix (v : A → ℂ) : Matrix A A ℂ := Matrix.vecMulVec v (star v)

theorem branch_pureMatrix (K : Matrix B A ℂ) (v : A → ℂ) :
    K * pureMatrix v * Kᴴ = pureMatrix (K *ᵥ v) := by
  simp only [pureMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.star_mulVec]

theorem instrumentEvent_pure_trace (K : J → Matrix B A ℂ) (S : Finset J)
    (v : A → ℂ) :
    (Matrix.trace (instrumentEvent K S (pureMatrix v))).re =
      ∑ j ∈ S, ∑ b, Complex.normSq ((K j *ᵥ v) b) := by
  simp only [instrumentEvent, branch_pureMatrix, Matrix.trace_sum, Complex.re_sum]
  simp only [pureMatrix, Matrix.trace_vecMulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

end InstrumentAlgebra
end
end RecognitionPhysics.Foundation.NativeCurrentQuantumInstrument
