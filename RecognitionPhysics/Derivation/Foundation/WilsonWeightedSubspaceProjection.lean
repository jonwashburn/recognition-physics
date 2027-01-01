import RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
import RecognitionPhysics.Derivation.Foundation.WilsonWeightedProjectionBounds

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedSubspaceProjection
open Matrix Module WilsonCompressedPrecision WilsonConditionalInverseComparison
open WilsonNativeLeaveOneFaceBound WilsonWeightedMinorExpansion
open WilsonWeightedVolumeProjection WilsonWeightedProjectionBounds
open scoped BigOperators InnerProductSpace
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
variable (E : Submodule ℝ (EuclideanSpace ℝ ι))

def basisMatrix (b : Basis n ℝ E) : Matrix ι n ℝ := fun i j => (b j : EuclideanSpace ℝ ι) i

theorem basisMatrix_synthesis (b : Basis n ℝ E) (v : n → ℝ) (i : ι) :
    (b.equivFun.symm v : EuclideanSpace ℝ ι) i = (basisMatrix E b *ᵥ v) i := by
  rw [Basis.equivFun_symm_apply]
  simp [basisMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]

theorem basisMatrix_injective (b : Basis n ℝ E) : Function.Injective (basisMatrix E b).mulVec := by
  intro v w h
  apply b.equivFun.symm.injective
  apply Subtype.ext
  ext i
  rw [basisMatrix_synthesis,basisMatrix_synthesis,h]

theorem basisMatrix_analysis (b : Basis n ℝ E) (y : E) :
    basisMatrix E b *ᵥ b.equivFun y = (fun i => (y : EuclideanSpace ℝ ι) i) := by
  funext i
  rw [← basisMatrix_synthesis,b.equivFun.symm_apply_apply]

def subspaceProjection (t : ι → ℝ) (ht : ∀ i, 0 < t i) (x : EuclideanSpace ℝ ι) : E :=
  inverse (compressedPrecision E t) (compressedPrecision_strict_positive E t ht)
    (E.orthogonalProjection (diagonalPrecision t x))

theorem subspaceProjection_normal (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (x : EuclideanSpace ℝ ι) (v : E) :
    (∑ i, t i * (v : EuclideanSpace ℝ ι) i *
      (subspaceProjection E t ht x : EuclideanSpace ℝ ι) i) =
      ∑ i, t i * (v : EuclideanSpace ℝ ι) i * x i := by
  rw [← compressedPrecision_hform]
  unfold subspaceProjection
  rw [inverse_equation,Submodule.inner_orthogonalProjection_eq_of_mem_left]
  exact diagonalPrecision_hform t _ x

theorem subspaceProjection_coefficients (b : Basis n ℝ E) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (x : EuclideanSpace ℝ ι) :
    b.equivFun (subspaceProjection E t ht x) = weightedCoefficients (basisMatrix E b) t x := by
  let J := basisMatrix E b
  let y := subspaceProjection E t ht x
  have hd : (weightedGram J t).det ≠ 0 :=
    ne_of_gt (weightedGram_det_pos J t ht (basisMatrix_injective E b))
  have hn : weightedGram J t *ᵥ b.equivFun y =
      (J.transpose * Matrix.diagonal t) *ᵥ (fun i => x i) := by
    rw [weightedGram,← Matrix.mulVec_mulVec,basisMatrix_analysis]
    funext j
    have h := subspaceProjection_normal E t ht x (b j)
    simpa only [Matrix.mulVec,dotProduct,Matrix.mul_diagonal,Matrix.transpose_apply,
      J,basisMatrix,mul_comm,mul_left_comm,mul_assoc,y] using h
  have hh := congrArg (fun v => (weightedGram J t)⁻¹ *ᵥ v) hn
  dsimp only at hh
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec] at hh
  exact hh

theorem subspaceProjection_eq_weightedProjection (b : Basis n ℝ E) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (x : EuclideanSpace ℝ ι) (i : ι) :
    (subspaceProjection E t ht x : EuclideanSpace ℝ ι) i =
      weightedProjection (basisMatrix E b) t x i := by
  have h := congrFun (basisMatrix_analysis E b (subspaceProjection E t ht x)) i
  rw [subspaceProjection_coefficients] at h
  exact h.symm

theorem subspaceProjection_uniform (b : Basis n ℝ E) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) (x : EuclideanSpace ℝ ι)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (i : ι) :
    |(subspaceProjection E t ht x : EuclideanSpace ℝ ι) i| ≤
      geometricConstant (basisMatrix E b) * B := by
  rw [subspaceProjection_eq_weightedProjection E b]
  exact weightedProjection_precision_uniform _ t ht (basisMatrix_injective E b) x i B hB hx

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedSubspaceProjection
