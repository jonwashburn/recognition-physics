import RecognitionPhysics.Derivation.Foundation.WilsonWeightedMinorExpansion

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection
open Matrix Equiv Finset Function WilsonWeightedMinorExpansion
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem det_mul_inverse_coordinate (A : Matrix n n ℝ) (b : n → ℝ)
    (hd : A.det ≠ 0) (j : n) :
    A.det * (A⁻¹ *ᵥ b) j = (A.updateCol j b).det := by
  have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A b (isUnit_iff_ne_zero.mpr hd)) j
  simpa only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply] using h

theorem squared_det_inverse_coordinate (A : Matrix n n ℝ) (b : n → ℝ) (j : n) :
    A.det^2 * (A⁻¹ *ᵥ b) j = A.det*(A.updateCol j b).det := by
  by_cases hd : A.det = 0
  · simp [hd]
  · have h := det_mul_inverse_coordinate A b hd j
    calc
      _ = A.det*(A.det*(A⁻¹ *ᵥ b) j) := by ring
      _ = _ := by rw [h]

def weightedCoefficients (J : Matrix ι n ℝ) (t : ι → ℝ) (x : ι → ℝ) : n → ℝ :=
  (weightedGram J t)⁻¹ *ᵥ ((J.transpose * Matrix.diagonal t) *ᵥ x)

def minorCoefficients (J : Matrix ι n ℝ) (p : n → ι) (x : ι → ℝ) : n → ℝ :=
  (J.submatrix p id)⁻¹ *ᵥ (x ∘ p)

theorem weightedCoefficients_volume (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (x : ι → ℝ) (j : n) :
    weightedCoefficients J t x j =
      ∑ p : n → ι, volumeWeight J t p * minorCoefficients J p x j := by
  let G := weightedGram J t
  let F := (Fintype.card n).factorial
  have hF : (F : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (Fintype.card n)
  have hu : G.updateCol j ((J.transpose * Matrix.diagonal t) *ᵥ x) =
      (J.transpose * Matrix.diagonal t) * (J.updateCol j x) := by
    ext a b
    by_cases hb : b=j
    · subst b; simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
    · simp [Matrix.updateCol, hb, G, weightedGram, Matrix.mul_apply]
  have hm (p : n → ι) : (J.updateCol j x).submatrix p id =
      (J.submatrix p id).updateCol j (x ∘ p) := by
    rfl
  have he (p : n → ι) : (J.transpose * Matrix.diagonal t).submatrix id p =
      (J.submatrix p id).transpose * Matrix.diagonal (t ∘ p) := by
    ext a b
    simp [Matrix.mul_diagonal]
  have hc := cauchy_binet_ordered (J.transpose * Matrix.diagonal t) (J.updateCol j x)
  rw [← hu] at hc
  simp only [he,hm,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at hc
  have hg := det_mul_inverse_coordinate G ((J.transpose * Matrix.diagonal t) *ᵥ x) hd j
  apply (mul_left_cancel₀ (mul_ne_zero hF hd))
  change (F:ℝ)*G.det*weightedCoefficients J t x j = _
  calc
    _ = (F:ℝ)*(G.updateCol j ((J.transpose * Matrix.diagonal t) *ᵥ x)).det := by
      rw [← hg]; dsimp [weightedCoefficients,G]; ring
    _ = ∑ p : n → ι, ((J.submatrix p id).det * ∏ i, t (p i)) *
        ((J.submatrix p id).updateCol j (x ∘ p)).det := hc
    _ = ∑ p : n → ι, minorWeight J t p * minorCoefficients J p x j := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp [minorWeight,minorCoefficients]
      rw [show (J.submatrix p id).det^2 * (∏ i, t (p i)) *
          ((J.submatrix p id)⁻¹ *ᵥ (x ∘ p)) j =
          (J.submatrix p id).det^2 * ((J.submatrix p id)⁻¹ *ᵥ (x ∘ p)) j *
            (∏ i, t (p i)) by ring, squared_det_inverse_coordinate]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [volumeWeight,G,F]
      field_simp

def weightedProjection (J : Matrix ι n ℝ) (t : ι → ℝ) (x : ι → ℝ) : ι → ℝ :=
  J *ᵥ weightedCoefficients J t x

def minorProjection (J : Matrix ι n ℝ) (p : n → ι) (x : ι → ℝ) : ι → ℝ :=
  J *ᵥ minorCoefficients J p x

theorem weightedProjection_volume (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (x : ι → ℝ) (a : ι) :
    weightedProjection J t x a =
      ∑ p : n → ι, volumeWeight J t p * minorProjection J p x a := by
  simp only [weightedProjection,minorProjection,Matrix.mulVec,dotProduct,
    weightedCoefficients_volume J t hd,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection
