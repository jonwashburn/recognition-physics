import RecognitionPhysics.Derivation.Foundation.SpatialAlternatingResponse
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

namespace RecognitionPhysics.Derivation.Foundation.SpatialCrossProductWitness

open Matrix
open scoped BigOperators Matrix
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def directionBracket : V →ₗ[ℝ] V →ₗ[ℝ] V := crossProduct
def directionMetric : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ

@[simp] theorem directionBracket_apply (u v : V) :
    directionBracket u v = u ⨯₃ v := rfl

@[simp] theorem directionMetric_apply (u v : V) :
    directionMetric u v = u ⬝ᵥ v := rfl

theorem directionMetric_symmetric (u v : V) :
    directionMetric u v = directionMetric v u := dotProduct_comm u v

theorem directionMetric_positive (v : V) (hv : v ≠ 0) :
    0 < directionMetric v v := by
  have hnonneg : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have hne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

theorem directionBracket_alternating (v : V) : directionBracket v v = 0 :=
  cross_self v

theorem dotProduct_rotation (R : M) (hR : R.transpose * R = 1) (u v : V) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]

private theorem transformed_rows (R : M) (u v w : V) :
    ![R *ᵥ u, R *ᵥ v, R *ᵥ w] = @HMul.hMul M M M inferInstance ![u,v,w] R.transpose := by
  ext i j
  fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct, mul_comm]

theorem tripleProduct_proper (R : M) (hdet : R.det = 1) (u v w : V) :
    (R *ᵥ u) ⬝ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) = u ⬝ᵥ (v ⨯₃ w) := by
  rw [triple_product_eq_det, transformed_rows, Matrix.det_mul,
    Matrix.det_transpose, hdet, mul_one, ← triple_product_eq_det]

theorem crossProduct_proper (R : M) (hR : R.transpose * R = 1)
    (hdet : R.det = 1) (u v : V) :
    (R *ᵥ u) ⨯₃ (R *ᵥ v) = R *ᵥ (u ⨯₃ v) := by
  have hdual : R.transpose *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) = u ⨯₃ v := by
    apply dotProduct_eq
    intro w
    calc
      (R.transpose *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v))) ⬝ᵥ w =
          w ⬝ᵥ (R.transpose *ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v))) := dotProduct_comm _ _
      _ = (R *ᵥ w) ⬝ᵥ ((R *ᵥ u) ⨯₃ (R *ᵥ v)) := by
        rw [dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (u ⨯₃ v) := tripleProduct_proper R hdet w u v
      _ = (u ⨯₃ v) ⬝ᵥ w := dotProduct_comm _ _
  have hRR : R * R.transpose = 1 := Matrix.mul_eq_one_comm.mp hR
  have h := congrArg (fun z : V => R *ᵥ z) hdual
  simpa only [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec] using h

theorem directionBracket_nonzero : ∃ u v : V, directionBracket u v ≠ 0 := by
  refine ⟨![1,0,0], ![0,1,0], ?_⟩
  intro h
  have h2 := congrFun h (2 : Fin 3)
  norm_num [directionBracket, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h2

theorem proper_rotation_bracket_nonvacuous :
    ∃ (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      (∀ u v, G u v = G v u) ∧
      (∀ v, v ≠ 0 → 0 < G v v) ∧
      (∀ v, B v v = 0) ∧
      (∀ R : M, R.transpose * R = 1 → R.det = 1 →
        ∀ u v, G (R *ᵥ u) (R *ᵥ v) = G u v) ∧
      (∀ R : M, R.transpose * R = 1 → R.det = 1 →
        ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ (B u v)) ∧
      (∃ u v, B u v ≠ 0) := by
  refine ⟨directionBracket, directionMetric, directionMetric_symmetric,
    directionMetric_positive, directionBracket_alternating, ?_, ?_,
    directionBracket_nonzero⟩
  · intro R hR _ u v
    exact dotProduct_rotation R hR u v
  · intro R hR hdet u v
    exact crossProduct_proper R hR hdet u v

end
end RecognitionPhysics.Derivation.Foundation.SpatialCrossProductWitness
