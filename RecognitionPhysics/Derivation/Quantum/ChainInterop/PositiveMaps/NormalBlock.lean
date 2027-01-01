import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.BlockKernel
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem normal_kernel_adjoint {B : Type*} [Fintype B]
    (D : Operator B) (hD : Dᴴ * D = D * Dᴴ) (z : B → ℂ)
    (hz : D *ᵥ z = 0) : Dᴴ *ᵥ z = 0 := by
  have hq : star z ⬝ᵥ ((D * Dᴴ) *ᵥ z) = 0 := by
    rw [← hD, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, dotProduct_zero]
  have hv : star z ᵥ* D = star (Dᴴ *ᵥ z) := by
    simpa only [Matrix.conjTranspose_conjTranspose, star_star]
      using Matrix.vecMul_conjTranspose Dᴴ (star z)
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, hv] at hq
  exact dotProduct_star_self_eq_zero.mp hq

theorem normal_adjoint_eigenvector {B : Type*} [Fintype B] [DecidableEq B]
    (M : Operator B) (hM : Mᴴ * M = M * Mᴴ) (t : ℂ) (z : B → ℂ)
    (hz : M *ᵥ z = t • z) : Mᴴ *ᵥ z = star t • z := by
  let D := M - t • (1 : Operator B)
  have hD : Dᴴ * D = D * Dᴴ := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul]
    rw [hM, mul_comm (star t) t]
    abel
  have hzD : D *ᵥ z = 0 := by
    simp [D, Matrix.sub_mulVec, Matrix.smul_mulVec, hz]
  have ha := normal_kernel_adjoint D hD z hzD
  apply sub_eq_zero.mp
  simpa [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.sub_mulVec, Matrix.smul_mulVec] using ha

theorem normal_common_eigenvector {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B]
    (M : Operator B) (hM : Mᴴ * M = M * Mᴴ) :
    ∃ t : ℂ, ∃ z : B → ℂ,
      z ≠ 0 ∧ M *ᵥ z = t • z ∧ Mᴴ *ᵥ z = star t • z := by
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨z, hmem, hne⟩ := ht.exists_hasEigenvector
  have hz : M *ᵥ z = t • z := Module.End.mem_eigenspace_iff.mp hmem
  exact ⟨t, z, hne, hz, normal_adjoint_eigenvector M hM t z hz⟩

theorem localBlock_adjoint {A B : Type*} {X : Bipartite A B}
    (hX : X.IsHermitian) (a b : A) : (localBlock X a b)ᴴ = localBlock X b a := by
  ext i j
  exact congrFun (congrFun hX.eq (b,i)) (a,j)

theorem normal_block_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B]
    {X : Bipartite (Fin 2) B} (hX : X.IsHermitian)
    (h0 : localBlock X 0 0 = 1)
    (hn : (localBlock X 0 1)ᴴ * localBlock X 0 1 =
      localBlock X 0 1 * (localBlock X 0 1)ᴴ) :
    ∃ u : Fin 2 → ℂ, ∃ v : B → ℂ,
      productVector u v ≠ 0 ∧
      X *ᵥ localLift 0 v = productVector u v ∧
      partialTransposeLeft X *ᵥ localLift 0 v = productVector (star u) v := by
  obtain ⟨t, z, hne, hz, ha⟩ := normal_common_eigenvector (localBlock X 0 1) hn
  have h10 : localBlock X 1 0 = (localBlock X 0 1)ᴴ :=
    (localBlock_adjoint hX 0 1).symm
  refine ⟨fun a => if a = 0 then 1 else star t, z, ?_, ?_, ?_⟩
  · intro hp
    apply hne
    ext b
    simpa [productVector] using congrFun hp (0,b)
  · ext ⟨a,b⟩
    fin_cases a
    · simp [mulVec_localLift, h0, productVector]
    · simpa [mulVec_localLift, h10, productVector] using congrFun ha b
  · ext ⟨a,b⟩
    fin_cases a
    · simp [mulVec_localLift, h0, productVector]
    · simpa [mulVec_localLift, productVector] using congrFun hz b

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
