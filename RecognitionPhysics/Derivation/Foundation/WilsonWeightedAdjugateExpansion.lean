import RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedAdjugateExpansion
open Matrix Finset WilsonWeightedMinorExpansion
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def cofactorDirection (J : Matrix ι (Fin (n+1)) ℝ) (p : Fin n → ι)
    (j : Fin (n+1)) : ℝ :=
  (-1)^(j : ℕ) * (J.submatrix p j.succAbove).det

theorem weightedGram_adjugate_expansion (J : Matrix ι (Fin (n+1)) ℝ)
    (t : ι → ℝ) (i j : Fin (n+1)) :
    (n.factorial : ℝ) * (weightedGram J t).adjugate i j =
      ∑ p : Fin n → ι, (∏ k, t (p k)) * cofactorDirection J p i *
        cofactorDirection J p j := by
  let A := (J.transpose * Matrix.diagonal t).submatrix j.succAbove id
  let B := J.submatrix id i.succAbove
  have hab : (weightedGram J t).submatrix j.succAbove i.succAbove = A * B := by
    ext a b
    simp [A, B, weightedGram, Matrix.mul_apply]
  have ha (p : Fin n → ι) : A.submatrix id p =
      (J.submatrix p j.succAbove).transpose * Matrix.diagonal (t ∘ p) := by
    ext a b
    simp [A, Matrix.mul_diagonal]
  have hb (p : Fin n → ι) : B.submatrix p id = J.submatrix p i.succAbove := rfl
  have hc := cauchy_binet_ordered A B
  simp only [Fintype.card_fin, ha, hb, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal] at hc
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, hab]
  calc
    _ = (-1 : ℝ)^((j : ℕ)+(i : ℕ)) * ((n.factorial : ℝ)*(A*B).det) := by ring
    _ = _ := by
      rw [hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [cofactorDirection, pow_add, Function.comp_apply]
      ring

def cofactorWeight (J : Matrix ι (Fin (n+1)) ℝ) (t : ι → ℝ)
    (p : Fin n → ι) : ℝ :=
  (∏ k, t (p k)) / ((n.factorial : ℝ) * (weightedGram J t).det)

theorem cofactorWeight_nonneg (J : Matrix ι (Fin (n+1)) ℝ) (t : ι → ℝ)
    (ht : ∀ k, 0 ≤ t k) (hd : 0 ≤ (weightedGram J t).det) (p : Fin n → ι) :
    0 ≤ cofactorWeight J t p := by
  exact div_nonneg (Finset.prod_nonneg fun k _ => ht (p k)) (mul_nonneg (by positivity) hd)

theorem weightedGram_inverse_expansion (J : Matrix ι (Fin (n+1)) ℝ)
    (t : ι → ℝ) (hd : (weightedGram J t).det ≠ 0) (i j : Fin (n+1)) :
    (weightedGram J t)⁻¹ i j =
      ∑ p : Fin n → ι, cofactorWeight J t p * cofactorDirection J p i *
        cofactorDirection J p j := by
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he := weightedGram_adjugate_expansion J t i j
  apply (mul_left_cancel₀ (mul_ne_zero hf hd))
  rw [Matrix.inv_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  calc
    _ = (n.factorial : ℝ) * (weightedGram J t).adjugate i j := by field_simp
    _ = _ := he
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      unfold cofactorWeight
      field_simp

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedAdjugateExpansion
