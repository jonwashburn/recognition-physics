import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeTensorMatrixLifts
open Matrix
open scoped Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local instance {K : Type*} [Fintype K] [DecidableEq K] : CStarAlgebra (Matrix K K ℂ) where

def left (M : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ := M ⊗ₖ 1
def right (N : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ := 1 ⊗ₖ N

def leftHom : Matrix A A ℂ →⋆ₙₐ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := left
  map_zero' := by simp [left]
  map_add' M N := by simp [left, add_kronecker]
  map_mul' M N := by simp only [left, ← mul_kronecker_mul, one_mul]
  map_smul' c M := by simp [left, smul_kronecker]
  map_star' M := by simp [left, Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

def rightHom : Matrix B B ℂ →⋆ₙₐ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := right
  map_zero' := by simp [right]
  map_add' M N := by simp [right, kronecker_add]
  map_mul' M N := by simp only [right, ← mul_kronecker_mul, one_mul]
  map_smul' c M := by simp [right, kronecker_smul]
  map_star' M := by simp [right, Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

theorem left_injective [Nonempty B] : Function.Injective (left (A := A) (B := B)) := by
  intro M N h
  let b := Classical.choice (inferInstance : Nonempty B)
  ext i j
  have he := congrArg (fun Q : Matrix (A × B) (A × B) ℂ => Q (i,b) (j,b)) h
  simpa [left, kronecker_apply] using he

theorem right_injective [Nonempty A] : Function.Injective (right (A := A) (B := B)) := by
  intro M N h
  let a := Classical.choice (inferInstance : Nonempty A)
  ext i j
  have he := congrArg (fun Q : Matrix (A × B) (A × B) ℂ => Q (a,i) (a,j)) h
  simpa [right, kronecker_apply] using he

theorem left_norm [Nonempty B] (M : Matrix A A ℂ) : ‖left (B := B) M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (leftHom (A := A) (B := B)) left_injective M

theorem right_norm [Nonempty A] (N : Matrix B B ℂ) : ‖right (A := A) N‖ = ‖N‖ :=
  NonUnitalStarAlgHom.norm_map (rightHom (A := A) (B := B)) right_injective N

theorem left_right_commute (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    Commute (left M) (right N) := by
  change (M ⊗ₖ (1:Matrix B B ℂ))*((1:Matrix A A ℂ) ⊗ₖ N) =
    ((1:Matrix A A ℂ) ⊗ₖ N)*(M ⊗ₖ (1:Matrix B B ℂ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

theorem left_nonneg {M : Matrix A A ℂ} (hM : M.PosSemidef) : (left (B := B) M).PosSemidef :=
  hM.kronecker Matrix.PosSemidef.one

theorem right_nonneg {N : Matrix B B ℂ} (hN : N.PosSemidef) : (right (A := A) N).PosSemidef :=
  Matrix.PosSemidef.one.kronecker hN

theorem kronecker_norm_le [Nonempty A] [Nonempty B] (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    ‖M ⊗ₖ N‖ ≤ ‖M‖ * ‖N‖ := by
  have he : M ⊗ₖ N = left M * right N := by
    simp only [left, right, ← mul_kronecker_mul, mul_one, one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans_eq (by rw [left_norm, right_norm])

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeTensorMatrixLifts
