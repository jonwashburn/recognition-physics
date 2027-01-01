import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeTensorMatrixLifts
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMatrixSquareRootIntertwining
open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
local instance {ι : Type*} [Fintype ι] [DecidableEq ι] : CStarAlgebra (Matrix ι ι ℂ) where

theorem block_nonneg {H : Matrix m m ℂ} {K : Matrix n n ℂ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    0 ≤ Matrix.fromBlocks H (0 : Matrix m n ℂ) 0 K := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK
  have he : star (Matrix.fromBlocks U (0 : Matrix m n ℂ) 0 V) *
      Matrix.fromBlocks U (0 : Matrix m n ℂ) 0 V = Matrix.fromBlocks H 0 0 K := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    simpa only [Matrix.star_eq_conjTranspose] using congrArg₂
      (fun A B => Matrix.fromBlocks A (0 : Matrix m n ℂ) 0 B) hU.symm hV.symm
  rw [← he]
  exact star_mul_self_nonneg _

theorem sqrt_block {H : Matrix m m ℂ} {K : Matrix n n ℂ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    CFC.sqrt (Matrix.fromBlocks H (0 : Matrix m n ℂ) 0 K) =
      Matrix.fromBlocks (CFC.sqrt H) 0 0 (CFC.sqrt K) := by
  apply (CFC.sqrt_eq_iff _ _ (block_nonneg hH hK)
    (block_nonneg (CFC.sqrt_nonneg H) (CFC.sqrt_nonneg K))).2
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, CFC.sqrt_mul_sqrt_self H hH, CFC.sqrt_mul_sqrt_self K hK]

theorem sqrt_intertwines {H : Matrix m m ℂ} {K : Matrix n n ℂ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (J : Matrix m n ℂ) (hJ : H*J=J*K) :
    CFC.sqrt H*J=J*CFC.sqrt K := by
  let D := Matrix.fromBlocks H (0 : Matrix m n ℂ) 0 K
  let O := Matrix.fromBlocks (0 : Matrix m m ℂ) J (0 : Matrix n m ℂ) 0
  have hc : Commute D O := by
    change D*O=O*D
    simp only [D,O,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      add_zero,zero_add,hJ]
  have hs : Commute (CFC.sqrt D) O := by
    rw [CFC.sqrt]
    exact hc.cfcₙ_nnreal NNReal.sqrt
  have he := congrArg Matrix.toBlocks₁₂ hs.eq
  rw [show CFC.sqrt D = Matrix.fromBlocks (CFC.sqrt H) 0 0 (CFC.sqrt K) from
    sqrt_block hH hK] at he
  simpa only [O, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero,zero_add,Matrix.toBlocks_fromBlocks₁₂] using he

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMatrixSquareRootIntertwining
