import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankTwoSchurShift

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def localRightMatrix {A B C : Type*} [DecidableEq A] (S : Matrix C B ℂ) :
    Matrix (A × C) (A × B) ℂ :=
  fun i j => if i.1 = j.1 then S i.2 j.2 else 0

def localCongruence {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (S : Matrix C B ℂ) (X : Bipartite A B) : Bipartite A C :=
  localRightMatrix S * X * (localRightMatrix S)ᴴ

theorem localRightMatrix_one {A B : Type*} [DecidableEq A] [DecidableEq B] :
    localRightMatrix (A := A) (1 : Operator B) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [localRightMatrix, Matrix.one_apply, h, Prod.mk.injEq]

theorem localRightMatrix_mul {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype C] (S : Matrix D C ℂ) (T : Matrix C B ℂ) :
    localRightMatrix (A := A) S * localRightMatrix T = localRightMatrix (S * T) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    simp [localRightMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  · simp [localRightMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, h]

theorem localRightMatrix_product {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (S : Matrix C B ℂ) (u : A → ℂ) (v : B → ℂ) :
    localRightMatrix S *ᵥ productVector u v = productVector u (S *ᵥ v) := by
  ext ⟨a,i⟩
  simp [localRightMatrix, productVector, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, ite_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem localBlock_congruence {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (S : Matrix C B ℂ) (X : Bipartite A B) (a b : A) :
    localBlock (localCongruence S X) a b = S * localBlock X a b * Sᴴ := by
  ext i j
  simp [localCongruence, localBlock, localRightMatrix, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, apply_ite, ite_mul,
    Finset.sum_ite_irrel]

theorem localCongruence_leftTranspose {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] (S : Matrix C B ℂ) (X : Bipartite A B) :
    partialTransposeLeft (localCongruence S X) =
      localCongruence S (partialTransposeLeft X) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change localBlock (localCongruence S X) b a i j =
    localBlock (localCongruence S (partialTransposeLeft X)) a b i j
  rw [localBlock_congruence, localBlock_congruence, localBlock_leftTranspose]

theorem PPT.local_congruence {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype C] {X : Bipartite A B} (hX : PPT X) (S : Matrix C B ℂ) :
    PPT (localCongruence S X) := by
  refine ⟨hX.1.mul_mul_conjTranspose_same _, ?_⟩
  have hT : (partialTransposeLeft (localCongruence S X)).PosSemidef := by
    rw [localCongruence_leftTranspose]
    exact hX.left_positive.mul_mul_conjTranspose_same _
  have ht := hT.transpose
  simpa only [partialTransposeLeft_eq, Matrix.transpose_transpose] using ht

theorem localCongruence_one {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (X : Bipartite A B) : localCongruence (1 : Operator B) X = X := by
  simp only [localCongruence, localRightMatrix_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem localCongruence_comp {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype C] (S : Matrix C B ℂ) (T : Matrix D C ℂ) (X : Bipartite A B) :
    localCongruence T (localCongruence S X) = localCongruence (T * S) X := by
  simp only [localCongruence, ← localRightMatrix_mul (A := A), Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem localCongruence_range_image {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C]
    (S : Matrix C B ℂ) (T : Matrix B C ℂ) (hTS : T * S = 1)
    (X : Bipartite A B) (w v : A × B → ℂ) (hw : X *ᵥ w = v) :
    localCongruence S X *ᵥ ((localRightMatrix T)ᴴ *ᵥ w) =
      localRightMatrix S *ᵥ v := by
  have hL : localRightMatrix (A := A) T * localRightMatrix (A := A) S =
      (1 : Operator (A × B)) := by
    rw [localRightMatrix_mul, hTS, localRightMatrix_one]
  have hH : (localRightMatrix (A := A) S)ᴴ * (localRightMatrix (A := A) T)ᴴ =
      (1 : Operator (A × B)) := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  calc
    _ = localRightMatrix S *ᵥ (X *ᵥ
        (((localRightMatrix S)ᴴ * (localRightMatrix T)ᴴ) *ᵥ w)) := by
      simp only [localCongruence, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = _ := by rw [hH, Matrix.one_mulVec, hw]

theorem CommonProductRange.local_congruence {B C : Type*}
    [Fintype B] [DecidableEq B] [Fintype C]
    {X : Bipartite (Fin 2) B} (hX : CommonProductRange X)
    (S : Matrix C B ℂ) (T : Matrix B C ℂ) (hTS : T * S = 1) :
    CommonProductRange (localCongruence S X) := by
  obtain ⟨u, v, hne, ⟨w, hw⟩, ⟨z, hz⟩⟩ := hX
  have hback : T *ᵥ (S *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hTS, Matrix.one_mulVec]
  refine ⟨u, S *ᵥ v, ?_, ?_, ?_⟩
  · intro he
    apply hne
    have h := congrArg (fun q => localRightMatrix T *ᵥ q) he
    simpa only [localRightMatrix_product, hback, Matrix.mulVec_zero] using h
  · refine ⟨(localRightMatrix T)ᴴ *ᵥ w, ?_⟩
    rw [localCongruence_range_image S T hTS X w _ hw, localRightMatrix_product]
  · refine ⟨(localRightMatrix T)ᴴ *ᵥ z, ?_⟩
    rw [localCongruence_leftTranspose,
      localCongruence_range_image S T hTS (partialTransposeLeft X) z _ hz,
      localRightMatrix_product]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
