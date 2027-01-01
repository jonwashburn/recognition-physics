import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SupportProjection

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def coordinateInclusion {B : Type*} [DecidableEq B] (p : B → Prop) :
    Matrix B {i // p i} ℂ := (1 : Operator B).submatrix id Subtype.val

theorem coordinateInclusion_isometry {B : Type*} [Fintype B] [DecidableEq B]
    (p : B → Prop) [DecidablePred p] :
    (coordinateInclusion p)ᴴ * coordinateInclusion p = 1 := by
  simp only [coordinateInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  rw [← Matrix.submatrix_mul (1 : Operator B) 1 Subtype.val id Subtype.val
    Function.bijective_id, Matrix.one_mul]
  exact Matrix.submatrix_one Subtype.val Subtype.val_injective

theorem coordinateInclusion_sandwich {B : Type*} [Fintype B] [DecidableEq B]
    (p : B → Prop) [DecidablePred p] (M : Operator B) :
    (coordinateInclusion p)ᴴ * M * coordinateInclusion p =
      M.submatrix Subtype.val Subtype.val := by
  simp only [coordinateInclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  have hleft : (1 : Operator B).submatrix (Subtype.val : {i // p i} → B) id * M =
      M.submatrix (Subtype.val : {i // p i} → B) id := by
    simpa only [Matrix.submatrix_id_id, Matrix.one_mul] using
      (Matrix.submatrix_mul (1 : Operator B) M Subtype.val id id
        Function.bijective_id).symm
  rw [hleft, ← Matrix.submatrix_mul M 1 Subtype.val id Subtype.val Function.bijective_id,
    Matrix.mul_one]

theorem coordinateInclusion_projection {B : Type*} [Fintype B] [DecidableEq B]
    (p : B → Prop) [DecidablePred p] :
    coordinateInclusion p * (coordinateInclusion p)ᴴ =
      Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) := by
  classical
  ext i j
  by_cases hi : p i
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : {i // p i})]
    · by_cases hij : i = j
      · subst j
        simp [coordinateInclusion, Matrix.submatrix, Matrix.conjTranspose_apply,
          Matrix.one_apply, hi]
      · simp [coordinateInclusion, Matrix.submatrix, Matrix.conjTranspose_apply,
          Matrix.one_apply, hij, Ne.symm hij]
    · intro k _ hk
      have hik : i ≠ k.val := by
        intro he
        apply hk
        exact Subtype.ext he.symm
      simp [coordinateInclusion, Matrix.submatrix, Matrix.conjTranspose_apply,
        Matrix.one_apply, hik]
    · simp
  · have hik : ∀ k : {i // p i}, i ≠ k.val := by
      intro k he
      exact hi (he.symm ▸ k.property)
    simp [Matrix.mul_apply, coordinateInclusion, Matrix.submatrix,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.diagonal_apply, hi, hik]

theorem diagonal_coordinateSupport_complement {B : Type*} [Fintype B] [DecidableEq B]
    (p : B → Prop) [DecidablePred p] (d : B → ℂ)
    (hd : ∀ i, ¬p i → d i = 0) :
    Matrix.diagonal d * (1 - coordinateInclusion p * (coordinateInclusion p)ᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, coordinateInclusion_projection,
    Matrix.diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  funext i
  by_cases hi : p i
  · simp [hi]
  · simp [hi, hd i hi]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
