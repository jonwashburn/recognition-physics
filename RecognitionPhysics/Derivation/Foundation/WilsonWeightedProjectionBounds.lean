import RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedProjectionBounds
open Matrix Finset Function WilsonWeightedMinorExpansion WilsonWeightedVolumeProjection
open scoped BigOperators
noncomputable section
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem weightedGram_posDef (J : Matrix ι n ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hJ : Function.Injective J.mulVec) :
    (weightedGram J t).PosDef := by
  have h := (Matrix.PosDef.diagonal ht).conjTranspose_mul_mul_same hJ
  simpa only [weightedGram, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem weightedGram_det_pos (J : Matrix ι n ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hJ : Function.Injective J.mulVec) :
    0 < (weightedGram J t).det := (weightedGram_posDef J t ht hJ).det_pos

theorem weightedProjection_normal (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (x : ι → ℝ) :
    (J.transpose * Matrix.diagonal t) *ᵥ weightedProjection J t x =
      (J.transpose * Matrix.diagonal t) *ᵥ x := by
  unfold weightedProjection weightedCoefficients
  rw [Matrix.mulVec_mulVec,
    show J.transpose * Matrix.diagonal t * J = weightedGram J t from rfl,
    Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem weightedProjection_reproduces (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (v : n → ℝ) :
    weightedProjection J t (J *ᵥ v) = J *ᵥ v := by
  unfold weightedProjection weightedCoefficients
  rw [Matrix.mulVec_mulVec v (J.transpose * Matrix.diagonal t) J,
    show J.transpose * Matrix.diagonal t * J = weightedGram J t from rfl,
    Matrix.mulVec_mulVec v (weightedGram J t)⁻¹,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem weightedProjection_idempotent (J : Matrix ι n ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (x : ι → ℝ) :
    weightedProjection J t (weightedProjection J t x) = weightedProjection J t x :=
  weightedProjection_reproduces J t hd _

theorem weightedProjection_abs_le (J : Matrix ι n ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hd : (weightedGram J t).det ≠ 0)
    (x : ι → ℝ) (a : ι) (B : ℝ)
    (hB : ∀ p : n → ι, |minorProjection J p x a| ≤ B) :
    |weightedProjection J t x a| ≤ B := by
  rw [weightedProjection_volume J t hd]
  calc
    _ ≤ ∑ p : n → ι, |volumeWeight J t p * minorProjection J p x a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : n → ι, volumeWeight J t p * |minorProjection J p x a| := by
      apply Finset.sum_congr rfl
      intro p _
      rw [abs_mul, abs_of_nonneg (volumeWeight_nonneg J t ht p)]
    _ ≤ ∑ p : n → ι, volumeWeight J t p * B := by
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hB p)
        (volumeWeight_nonneg J t ht p)
    _ = B := by rw [← Finset.sum_mul, volumeWeight_sum J t hd, one_mul]

def geometricConstant (J : Matrix ι n ℝ) : ℝ :=
  ∑ p : n → ι, ∑ a : ι, ∑ j : n, |(J * (J.submatrix p id)⁻¹) a j|

theorem geometricConstant_nonneg (J : Matrix ι n ℝ) : 0 ≤ geometricConstant J := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem minorProjection_abs_le_geometric (J : Matrix ι n ℝ) (p : n → ι)
    (x : ι → ℝ) (a : ι) (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) :
    |minorProjection J p x a| ≤ geometricConstant J * B := by
  have hrow : (∑ j : n, |(J * (J.submatrix p id)⁻¹) a j|) ≤ geometricConstant J := by
    calc
      _ ≤ ∑ b : ι, ∑ j : n, |(J * (J.submatrix p id)⁻¹) b j| :=
        Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
          (Finset.mem_univ a)
      _ ≤ geometricConstant J := by
        unfold geometricConstant
        apply Finset.single_le_sum (f := fun q : n → ι =>
          ∑ b : ι, ∑ j : n, |(J * (J.submatrix q id)⁻¹) b j|)
        · intro q _
          exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => abs_nonneg _
        · exact Finset.mem_univ p
  unfold minorProjection minorCoefficients
  rw [Matrix.mulVec_mulVec]
  change |∑ j : n, (J * (J.submatrix p id)⁻¹) a j * x (p j)| ≤ _
  calc
    _ ≤ ∑ j : n, |(J * (J.submatrix p id)⁻¹) a j * x (p j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : n, |(J * (J.submatrix p id)⁻¹) a j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx (p j)) (abs_nonneg _)
    _ = (∑ j : n, |(J * (J.submatrix p id)⁻¹) a j|) * B := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow hB

theorem weightedProjection_precision_uniform (J : Matrix ι n ℝ) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hJ : Function.Injective J.mulVec)
    (x : ι → ℝ) (a : ι) (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) :
    |weightedProjection J t x a| ≤ geometricConstant J * B :=
  weightedProjection_abs_le J t (fun i => (ht i).le)
    (ne_of_gt (weightedGram_det_pos J t ht hJ)) x a _
    (fun p => minorProjection_abs_le_geometric J p x a B hB hx)

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedProjectionBounds
