import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedMinorExpansion
open Matrix Equiv Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n ι R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  [CommRing R]

theorem rectangular_det_expansion (A : Matrix n ι R) (B : Matrix ι n R) :
    (A*B).det = ∑ p : n → ι, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply',mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [submatrix_apply,id_eq,prod_mul_distrib]
  ring

private def precompose (σ : Equiv.Perm n) : (n → ι) ≃ (n → ι) where
  toFun p := p ∘ σ
  invFun p := p ∘ σ.symm
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

private theorem signed_permuted_expansion (A : Matrix n ι R) (B : Matrix ι n R)
    (σ : Equiv.Perm n) :
    (∑ p : n → ι, ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix id p).det *
      ∏ i, B (p (σ i)) i) = (A*B).det := by
  have hp (p : n → ι) : (A.submatrix id (p ∘ σ)).det =
      ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix id p).det := by
    convert Matrix.det_permute' σ (A.submatrix id p) using 1
  calc
    _ = ∑ p : n → ι, (A.submatrix id (p ∘ σ)).det * ∏ i, B (p (σ i)) i := by
      simp_rw [hp]
    _ = ∑ p : n → ι, (A.submatrix id p).det * ∏ i, B (p i) i :=
      (precompose (ι := ι) σ).sum_comp
        (fun p : n → ι => (A.submatrix id p).det * ∏ i, B (p i) i)
    _ = _ := (rectangular_det_expansion A B).symm

theorem cauchy_binet_ordered (A : Matrix n ι R) (B : Matrix ι n R) :
    ((Fintype.card n).factorial : R)*(A*B).det =
      ∑ p : n → ι, (A.submatrix id p).det*(B.submatrix p id).det := by
  symm
  calc
    _ = ∑ p : n → ι, ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : R)*(A.submatrix id p).det*∏ i, B (p (σ i)) i := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.det_apply' (B.submatrix p id),Finset.mul_sum]
      simp only [submatrix_apply,id_eq]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = ∑ σ : Equiv.Perm n, ∑ p : n → ι,
        ((Equiv.Perm.sign σ : ℤ) : R)*(A.submatrix id p).det*∏ i, B (p (σ i)) i :=
      Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm n, (A*B).det := by
      apply Finset.sum_congr rfl
      intro σ _
      exact signed_permuted_expansion A B σ
    _ = _ := by simp [Fintype.card_perm]

def weightedGram (J : Matrix ι n ℝ) (t : ι → ℝ) : Matrix n n ℝ :=
  J.transpose * Matrix.diagonal t * J

def minorWeight (J : Matrix ι n ℝ) (t : ι → ℝ) (p : n → ι) : ℝ :=
  (J.submatrix p id).det^2 * ∏ i, t (p i)

theorem weightedGram_det (J : Matrix ι n ℝ) (t : ι → ℝ) :
    ((Fintype.card n).factorial : ℝ)*(weightedGram J t).det =
      ∑ p : n → ι, minorWeight J t p := by
  have h := cauchy_binet_ordered (J.transpose * Matrix.diagonal t) J
  change _ = _ at h
  rw [weightedGram,h]
  apply Finset.sum_congr rfl
  intro p _
  have he : (J.transpose * Matrix.diagonal t).submatrix id p =
      (J.submatrix p id).transpose * Matrix.diagonal (t ∘ p) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [he,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  dsimp [minorWeight]
  ring

theorem minorWeight_nonneg (J : Matrix ι n ℝ) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (p : n → ι) : 0 ≤ minorWeight J t p :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => ht (p i)))

def volumeWeight (J : Matrix ι n ℝ) (t : ι → ℝ) (p : n → ι) : ℝ :=
  minorWeight J t p / (((Fintype.card n).factorial : ℝ)*(weightedGram J t).det)

theorem volumeWeight_sum (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det≠0) : (∑ p : n → ι, volumeWeight J t p)=1 := by
  simp only [volumeWeight,← Finset.sum_div,← weightedGram_det]
  exact div_self (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) hd)

theorem volumeWeight_nonneg (J : Matrix ι n ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (p : n → ι) : 0 ≤ volumeWeight J t p := by
  unfold volumeWeight
  rw [weightedGram_det]
  exact div_nonneg (minorWeight_nonneg J t ht p)
    (Finset.sum_nonneg (fun q _ => minorWeight_nonneg J t ht q))

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedMinorExpansion
