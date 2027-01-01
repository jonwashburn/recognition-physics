import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SchurRange

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem normalized_schur_positive {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : X.PosSemidef)
    (h0 : localBlock X 0 0 = 1) :
    (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1).PosSemidef := by
  let f : B ⊕ B → Fin 2 × B := Sum.elim (fun b => (0,b)) (fun b => (1,b))
  have heq : X.submatrix f f = Matrix.fromBlocks
      (1 : Operator B) (localBlock X 0 1) (localBlock X 0 1)ᴴ
      (localBlock X 1 1) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrFun (congrFun h0 i) j
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => exact (congrFun (congrFun (localBlock_adjoint hX.1 0 1) i) j).symm
      | inr j => rfl
  have h := hX.submatrix f
  rw [heq] at h
  letI : Invertible (1 : Operator B) := invertibleOne
  simpa only [inv_one, Matrix.mul_one] using
    (Matrix.PosDef.fromBlocks₁₁ (localBlock X 0 1) (localBlock X 1 1)
      (Matrix.PosDef.one : (1 : Operator B).PosDef)).mp h

theorem PPT.normalized_schur_positivities {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1).PosSemidef ∧
    (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ).PosSemidef := by
  refine ⟨normalized_schur_positive hX.1 h0, ?_⟩
  have h0T : localBlock (partialTransposeLeft X) 0 0 = 1 := by
    simpa only [localBlock_leftTranspose] using h0
  have h := normalized_schur_positive hX.left_positive h0T
  simpa only [localBlock_leftTranspose, ← localBlock_adjoint hX.1.1 0 1,
    Matrix.conjTranspose_conjTranspose] using h

theorem schur_complements_trace (B : Type*) [Fintype B]
    (M C : Operator B) :
    Matrix.trace (C - Mᴴ * M) = Matrix.trace (C - M * Mᴴ) := by
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Mᴴ M]

theorem schur_complements_difference (B : Type*) [Fintype B]
    (M C : Operator B) :
    (C - M * Mᴴ) - (C - Mᴴ * M) = Mᴴ * M - M * Mᴴ := by
  abel

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
