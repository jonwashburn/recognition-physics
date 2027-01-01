import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Data.Matrix.Composition

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeOperatorMatrixFlattening
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {P D : Type*} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 600000

abbrev Op (D : Type*) [Fintype D] := EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D
local instance opCStar : CStarAlgebra (Op D) := inferInstance

def operatorMatrix : Op D ≃⋆ₐ[ℂ] Matrix D D ℂ := Matrix.toEuclideanCLM.symm

def coefficientEquiv : Matrix P P (Op D) ≃⋆ₐ[ℂ] Matrix P P (Matrix D D ℂ) :=
  StarAlgEquiv.ofAlgEquiv (operatorMatrix (D:=D)).toAlgEquiv.mapMatrix (by
      intro A
      ext i j k l
      change operatorMatrix (star (A j i)) k l = star (operatorMatrix (A j i) l k)
      rw [map_star]
      rfl)

def matrixFlatten : Matrix P P (Matrix D D ℂ) ≃⋆ₐ[ℂ] Matrix (P×D) (P×D) ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.compAlgEquiv P D ℂ ℂ) (by intro A; rfl)

def flatten : CStarMatrix P P (Op D) ≃⋆ₐ[ℂ] CStarMatrix (P×D) (P×D) ℂ :=
  ((CStarMatrix.ofMatrixStarAlgEquiv (n:=P) (A:=Op D)).symm.trans
    (coefficientEquiv (P:=P) (D:=D))).trans
    ((matrixFlatten (P:=P) (D:=D)).trans
      (CStarMatrix.ofMatrixStarAlgEquiv (n:=P×D) (A:=ℂ)))

theorem flatten_entry (A : CStarMatrix P P (Op D)) (i j : P) (k l : D) :
    flatten A (i,k) (j,l)=operatorMatrix (A i j) k l := rfl

theorem unflatten_entry (A : CStarMatrix (P×D) (P×D) ℂ) (i j : P) :
    flatten.symm A i j=Matrix.toEuclideanCLM (n:=D) (𝕜:=ℂ) (fun k l => A (i,k) (j,l)) := rfl

theorem flatten_norm (A : CStarMatrix P P (Op D)) : ‖flatten A‖=‖A‖ :=
  NonUnitalStarAlgHom.norm_map flatten flatten.injective A

theorem flatten_isometry : Isometry (flatten (P:=P) (D:=D)) :=
  NonUnitalStarAlgHom.isometry flatten flatten.injective

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeOperatorMatrixFlattening
