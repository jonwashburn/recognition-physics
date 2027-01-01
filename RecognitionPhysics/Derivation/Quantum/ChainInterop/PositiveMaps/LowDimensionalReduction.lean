import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem positive_zero_diagonal_column {A : Type*} [Fintype A] [DecidableEq A]
    {X : Operator A} (hX : X.PosSemidef) (i : A) (hi : X i i = 0) :
    ∀ j, X j i = 0 := by
  have hq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (X *ᵥ Pi.single i 1) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hz := (hX.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp hq
  intro j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hz j

theorem positive_zero_diagonal_row {A : Type*} [Fintype A] [DecidableEq A]
    {X : Operator A} (hX : X.PosSemidef) (i : A) (hi : X i i = 0) :
    ∀ j, X i j = 0 := by
  intro j
  have hc := positive_zero_diagonal_column hX i hi j
  have hh := congrFun (congrFun hX.isHermitian.eq i) j
  simpa [Matrix.conjTranspose_apply, hc] using hh.symm

theorem positive_sum_pure {A : Type*} [Fintype A] [DecidableEq A]
    {X : Operator A} (hX : X.PosSemidef) :
    ∃ n : ℕ, ∃ v : Fin n → A → ℂ, X = ∑ k, pure (v k) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, fun k i => star (B (e k) i), ?_⟩
  rw [hB]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.sum_apply, pure, Matrix.vecMulVec_apply,
    Pi.star_apply, star_star]
  exact (e.sum_comp (fun k => star (B k i) * B k j)).symm

def sliceEmbedding {A B : Type*} [DecidableEq A] (a : A) (Y : Operator B) :
    Bipartite A B :=
  fun i j => if i.1 = a then if j.1 = a then Y i.2 j.2 else 0 else 0

theorem sliceEmbedding_pure {A B : Type*} [DecidableEq A]
    (a : A) (w : B → ℂ) :
    sliceEmbedding a (pure w) = pure (productVector (Pi.single a 1) w) := by
  ext i j
  by_cases hi : i.1 = a <;> by_cases hj : j.1 = a <;>
    simp [sliceEmbedding, pure, productVector, Matrix.vecMulVec_apply,
      Pi.single_apply, hi, hj]

theorem sliceEmbedding_separable {A B : Type*} [DecidableEq A]
    [Fintype B] [DecidableEq B] (a : A) {Y : Operator B} (hY : Y.PosSemidef) :
    Separable (sliceEmbedding a Y) := by
  obtain ⟨n, w, hw⟩ := positive_sum_pure hY
  refine ⟨n, fun _ => Pi.single a 1, w, ?_⟩
  rw [hw]
  simp_rw [← sliceEmbedding_pure]
  ext i j
  by_cases hi : i.1 = a <;> by_cases hj : j.1 = a <;>
    simp [sliceEmbedding, Matrix.sum_apply, hi, hj]

theorem separable_of_single_slice_support {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : Bipartite A B} (hX : X.PosSemidef) (a : A)
    (hs : ∀ i j, i.1 ≠ a ∨ j.1 ≠ a → X i j = 0) : Separable X := by
  let Y : Operator B := X.submatrix (fun i => (a, i)) (fun i => (a, i))
  have he : X = sliceEmbedding a Y := by
    ext ⟨i, b⟩ ⟨j, c⟩
    change X (i, b) (j, c) = sliceEmbedding a Y (i, b) (j, c)
    by_cases hi : i = a <;> by_cases hj : j = a
    · simp [sliceEmbedding, Y, Matrix.submatrix, hi, hj]
    · simp [sliceEmbedding, hj, hs (i,b) (j,c) (Or.inr hj)]
    · simp [sliceEmbedding, hi, hs (i,b) (j,c) (Or.inl hi)]
    · simp [sliceEmbedding, hi, hs (i,b) (j,c) (Or.inl hi)]
  rw [he]
  exact sliceEmbedding_separable a (hX.submatrix (fun i => (a, i)))

theorem separable_of_zero_first_corner {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : X.PosSemidef)
    (h0 : ∀ b, X (0, b) (0, b) = 0) : Separable X := by
  apply separable_of_single_slice_support hX 1
  intro i j hij
  rcases hij with hi | hj
  · have hi0 : i.1 = 0 := by omega
    have hi' : i = (0, i.2) := Prod.ext hi0 rfl
    rw [hi']
    exact positive_zero_diagonal_row hX (0, i.2) (h0 i.2) j
  · have hj0 : j.1 = 0 := by omega
    have hj' : j = (0, j.2) := Prod.ext hj0 rfl
    rw [hj']
    exact positive_zero_diagonal_column hX (0, j.2) (h0 j.2) i

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
