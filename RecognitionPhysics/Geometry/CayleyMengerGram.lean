import RecognitionPhysics.Geometry.CayleyMengerN
import RecognitionPhysics.Geometry.CayleyMengerPolynomial
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RecognitionPhysics.Geometry.CayleyMengerN

open Matrix CayleyMengerPolynomial
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {n : ℕ}

/-- The matrix recovered by polarizing squared distances from vertex zero.
No sign or realizability assumptions go into this definition. -/
def edgeGram (D : SimplexSquaredDistances n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (D.distSq i.succ 0 + D.distSq j.succ 0 - D.distSq i.succ j.succ) / 2

theorem edgeGram_diag (D : SimplexSquaredDistances n) (i : Fin n) :
    edgeGram D i i = D.distSq i.succ 0 := by
  simp only [edgeGram, D.diag_zero]
  ring

private def firstTwo (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

private theorem firstTwo_zero : firstTwo n (.inl 0) = 0 := rfl

private theorem firstTwo_one : firstTwo n (.inl 1) = (0 : Fin (n + 1)).succ := rfl

private theorem firstTwo_rest (i : Fin n) : firstTwo n (.inr i) = i.succ.succ := by
  ext
  simp [firstTwo, Nat.add_comm]
  omega

private theorem vertex_zero : cmIndexVertex (0 : Fin (n + 2)) = none := by
  simp [cmIndexVertex]

private theorem vertex_succ (i : Fin (n + 1)) : cmIndexVertex i.succ = some i := by
  simp [cmIndexVertex]

private theorem vertex_one : cmIndexVertex (1 : Fin (n + 2)) = some 0 := vertex_succ 0

private def pivot : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

private theorem pivot_sq : pivot * pivot = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pivot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def rim (D : SimplexSquaredDistances n) : Matrix (Fin 2) (Fin n) ℝ :=
  fun i j => if i = 0 then 1 else D.distSq j.succ 0

private def tailBlock (D : SimplexSquaredDistances n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => D.distSq i.succ j.succ

private theorem split_blocks (D : SimplexSquaredDistances n) :
    (cmMatrixN D).submatrix (firstTwo n) (firstTwo n) =
      fromBlocks pivot (rim D) (rim D)ᵀ (tailBlock D) := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [firstTwo_zero, firstTwo_one, cmMatrixN, vertex_zero, vertex_one, D.diag_zero, pivot]
  · fin_cases i <;>
      simp [firstTwo_zero, firstTwo_one, firstTwo_rest, cmMatrixN, vertex_zero, vertex_succ, vertex_one,
        rim, D.symm 0]
  · fin_cases j <;>
      simp [firstTwo_zero, firstTwo_one, firstTwo_rest, cmMatrixN, vertex_zero, vertex_succ, vertex_one, rim]
  · simp [firstTwo_rest, cmMatrixN, vertex_succ, tailBlock]

private theorem schur (D : SimplexSquaredDistances n) :
    tailBlock D - (rim D)ᵀ * pivot * rim D = (-2 : ℝ) • edgeGram D := by
  ext i j
  simp [tailBlock, edgeGram, Matrix.mul_apply, Fin.sum_univ_two, rim, pivot]
  ring

/-- The Schur complement of the border and the first vertex is −2 times
the edge Gram matrix. This identity applies even to non-Euclidean tables. -/
theorem cmDetN_eq_gram (D : SimplexSquaredDistances n) :
    cmDetN D = (-1 : ℝ) ^ (n + 1) * 2 ^ n * (edgeGram D).det := by
  letI : Invertible pivot := ⟨pivot,pivot_sq,pivot_sq⟩
  have hi : ⅟pivot = pivot := rfl
  have hd : pivot.det = -1 := by norm_num [pivot, Matrix.det_fin_two]
  rw [cmDetN, ← det_submatrix_equiv_self (firstTwo n), split_blocks, det_fromBlocks₁₁,
    hi, hd, schur, det_smul, Fintype.card_fin, show (-2 : ℝ) = -1 * 2 by norm_num,
    mul_pow, pow_succ]
  ring

theorem simplexVolumeSqN_eq_gram (D : SimplexSquaredDistances n) :
    simplexVolumeSqN D = (edgeGram D).det / (n.factorial : ℝ) ^ 2 := by
  rw [simplexVolumeSqN, cmDetN_eq_gram, ← mul_assoc, ← mul_assoc,
    ← sq, ← pow_mul, mul_comm (n + 1), pow_mul]
  norm_num
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Realization uses all labelled distances. Coincident vertices are allowed. -/
def Realizes (D : SimplexSquaredDistances n) (p : Fin (n + 1) → E) : Prop :=
  ∀ i j, D.distSq i j = dist (p i) (p j) ^ 2

/-- Edge vectors based at vertex zero. -/
def edges (p : Fin (n + 1) → E) (i : Fin n) : E := p i.succ - p 0

theorem edges_dist (p : Fin (n + 1) → E) (i j : Fin n) :
    dist (p i.succ) (p j.succ) ^ 2 =
      ‖edges p i‖ ^ 2 - 2 * ⟪edges p i, edges p j⟫ + ‖edges p j‖ ^ 2 := by
  rw [← norm_sub_sq_real, dist_eq_norm, edges, edges, sub_sub_sub_cancel_right]

variable {D : SimplexSquaredDistances n} {p : Fin (n + 1) → E}

theorem realizes_iff_gram :
    Realizes D p ↔ gram ℝ (edges p) = edgeGram D := by
  constructor
  · intro h
    ext i j
    rw [gram_apply, edgeGram, h, h, h, edges_dist, dist_eq_norm, dist_eq_norm]
    simp only [edges]
    ring
  · intro h
    have ha (i j : Fin n) : ⟪edges p i, edges p j⟫ = edgeGram D i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h
    have hb (i : Fin n) : ‖edges p i‖ ^ 2 = D.distSq i.succ 0 := by
      rw [← real_inner_self_eq_norm_sq, ha, edgeGram_diag]
    have hc (i : Fin n) : D.distSq i.succ 0 = dist (p i.succ) (p 0) ^ 2 := by
      rw [← hb, edges, dist_eq_norm]
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [D.diag_zero]
      | succ j => rw [D.symm, hc, dist_comm]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hc _
      | succ j =>
        rw [edges_dist, hb, hb, ha, edgeGram]
        ring

theorem Realizes.posSemidef (h : Realizes D p) : (edgeGram D).PosSemidef := by
  rw [← realizes_iff_gram.mp h]
  exact posSemidef_gram ℝ _

/-- A real factorization G = Bᵀ B gives explicit coordinates. Vertex zero
is the origin and the remaining vertices are the columns of B. -/
def coordinates (B : Matrix (Fin n) (Fin n) ℝ) : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cons 0 fun j => WithLp.toLp 2 (fun i => B i j)

theorem coordinates_gram (B : Matrix (Fin n) (Fin n) ℝ) :
    gram ℝ (edges (coordinates B)) = Bᴴ * B := by
  ext i j
  simp [gram_apply, EuclideanSpace.inner_eq_star_dotProduct, edges, coordinates, dotProduct,
    Matrix.mul_apply, mul_comm]

/-- The squared distances have a labelled Euclidean realization exactly
when their recovered Gram matrix is positive semidefinite. -/
theorem realizable_iff_posSemidef :
    (∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n), Realizes D x) ↔
      (edgeGram D).PosSemidef := by
  constructor
  · rintro ⟨x,hx⟩
    exact hx.posSemidef
  · intro h
    obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Matrix.nonneg_iff_posSemidef.mpr h)
    exact ⟨coordinates B, realizes_iff_gram.mpr ((coordinates_gram B).trans hB.symm)⟩

theorem Realizes.euclidean (h : Realizes D p) :
    ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n), Realizes D x :=
  realizable_iff_posSemidef.mpr h.posSemidef

theorem affineIndependent_iff_edges :
    AffineIndependent ℝ p ↔ LinearIndependent ℝ (edges p) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
  simp [Function.comp_def, finSuccAboveEquiv_apply]
  rfl

theorem Realizes.posDef_iff (h : Realizes D p) :
    (edgeGram D).PosDef ↔ AffineIndependent ℝ p := by
  rw [← realizes_iff_gram.mp h, posDef_gram_iff_linearIndependent, affineIndependent_iff_edges]

theorem Realizes.volume_nonneg (h : Realizes D p) : 0 ≤ simplexVolumeSqN D := by
  rw [simplexVolumeSqN_eq_gram]
  exact div_nonneg h.posSemidef.det_nonneg (sq_nonneg _)

/-- Strict positivity detects exactly affine independence once the points
realize the distances. Without this hypothesis even the sign can mislead. -/
theorem Realizes.volume_pos_iff (h : Realizes D p) :
    0 < simplexVolumeSqN D ↔ AffineIndependent ℝ p := by
  have hf : 0 < (n.factorial : ℝ) ^ 2 := by positivity
  rw [simplexVolumeSqN_eq_gram, div_pos_iff_of_pos_right hf, ← h.posDef_iff]
  constructor
  · intro hd
    exact h.posSemidef.posDef_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne'))
  · exact fun hh => hh.det_pos

theorem Realizes.volume_zero_iff (h : Realizes D p) :
    simplexVolumeSqN D = 0 ↔ ¬AffineIndependent ℝ p := by
  rw [← h.volume_pos_iff, not_lt]
  exact ⟨fun he => he.le, fun he => le_antisymm he h.volume_nonneg⟩

theorem independent_realization_iff_posDef :
    (∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      Realizes D x ∧ AffineIndependent ℝ x) ↔ (edgeGram D).PosDef := by
  constructor
  · rintro ⟨x,hx,ha⟩
    exact hx.posDef_iff.mpr ha
  · intro h
    obtain ⟨x,hx⟩ := realizable_iff_posSemidef.mpr h.posSemidef
    exact ⟨x,hx,hx.posDef_iff.mp h⟩

/-- The columns are the Euclidean edge vectors, in vertex order. -/
def edgeMatrix (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => edges x j i

/-- In ambient dimension n the Gram formula squares the quotient of the oriented
edge determinant by n factorial. -/
theorem Realizes.volume_eq_coordinate_det_sq
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (h : Realizes D x) :
    simplexVolumeSqN D = ((edgeMatrix x).det / (n.factorial : ℝ)) ^ 2 := by
  have he : edgeGram D = (edgeMatrix x)ᵀ * edgeMatrix x := by
    rw [← realizes_iff_gram.mp h]
    ext i j
    simp [edgeMatrix, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Matrix.mul_apply, mul_comm]
  rw [simplexVolumeSqN_eq_gram, he, det_mul, det_transpose, div_pow, sq (edgeMatrix x).det]

theorem zero_dimensional (D : SimplexSquaredDistances 0) : simplexVolumeSqN D = 1 := by
  simp [simplexVolumeSqN_eq_gram]

/-- Tetrahedral edge squares in order 01, 02, 03, 12, 13, 23. -/
def edgeList (D : SimplexSquaredDistances 3) : SqEdges :=
  ![D.distSq 0 1, D.distSq 0 2, D.distSq 0 3, D.distSq 1 2, D.distSq 1 3, D.distSq 2 3]

/-- Fill the symmetric, zero-diagonal table in that same order. -/
def tetrahedron (a : SqEdges) : SimplexSquaredDistances 3 where
  distSq := !![0, a 0, a 1, a 2;
               a 0, 0, a 3, a 4;
               a 1, a 3, 0, a 5;
               a 2, a 4, a 5, 0]
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  diag_zero i := by fin_cases i <;> rfl

theorem edgeList_tetrahedron (a : SqEdges) : edgeList (tetrahedron a) = a := by
  funext i
  fin_cases i <;> rfl

theorem tetrahedron_edgeList (D : SimplexSquaredDistances 3) : tetrahedron (edgeList D) = D := by
  have he : (tetrahedron (edgeList D)).distSq = D.distSq := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (D.diag_zero _).symm | exact D.symm _ _
  suffices h : ∀ A B : SimplexSquaredDistances 3, A.distSq = B.distSq → A = B from h _ _ he
  rintro ⟨a,_,_⟩ ⟨b,_,_⟩ hab
  change a = b at hab
  cases hab
  rfl

private def halfSum (x y z : ℝ) : ℝ := (x + y - z) / 2

private theorem tetra_det (a : SqEdges) :
    (edgeGram (tetrahedron a)).det =
      let aa := halfSum (a 0) (a 0) 0
      let bb := halfSum (a 1) (a 1) 0
      let cc := halfSum (a 2) (a 2) 0
      let ab := halfSum (a 0) (a 1) (a 3)
      let ba := halfSum (a 1) (a 0) (a 3)
      let ac := halfSum (a 0) (a 2) (a 4)
      let ca := halfSum (a 2) (a 0) (a 4)
      let bc := halfSum (a 1) (a 2) (a 5)
      let cb := halfSum (a 2) (a 1) (a 5)
      aa * bb * cc - aa * bc * cb - ab * ba * cc + ab * bc * ca + ac * ba * cb -
        ac * bb * ca := by
  rw [det_fin_three]
  rfl

/-- The public cubic is exactly the bordered determinant, with no
realizability hypothesis. The opposite pairs are (0,5), (1,4), (2,3). -/
theorem cmDetN_tetrahedron (a : SqEdges) : cmDetN (tetrahedron a) = cm3 a := by
  rw [cmDetN_eq_gram, tetra_det, cm3]
  unfold halfSum
  ring

theorem cmDetN_eq_cm3 (D : SimplexSquaredDistances 3) : cmDetN D = cm3 (edgeList D) := by
  rw [← cmDetN_tetrahedron, tetrahedron_edgeList]

theorem volume_tetrahedron (a : SqEdges) :
    simplexVolumeSqN (tetrahedron a) = cm3 a / 288 := by
  rw [simplexVolumeSqN, cmDetN_tetrahedron]
  norm_num [Nat.factorial]

theorem regular_volume : simplexVolumeSqN (tetrahedron regularUnitSqEdges) = 1 / 72 := by
  rw [volume_tetrahedron, cm3_regular_unit]
  norm_num

theorem right_volume : simplexVolumeSqN (tetrahedron rightAngleUnitSqEdges) = 1 / 36 := by
  rw [volume_tetrahedron, cm3_rightAngle_unit]
  norm_num

/-- All six squared entries are positive. The recovered Gram matrix has
a positive determinant but a negative two-by-two principal minor. -/
def impossibleEdges : SqEdges := ![3,15,35,2,14,2]

theorem impossible_positive (i : Fin 6) : 0 < impossibleEdges i := by
  fin_cases i <;> norm_num [impossibleEdges]

theorem impossible_cubic : cm3 impossibleEdges = 440 := by
  have h0 : impossibleEdges 0 = 3 := rfl
  have h1 : impossibleEdges 1 = 15 := rfl
  have h2 : impossibleEdges 2 = 35 := rfl
  have h3 : impossibleEdges 3 = 2 := rfl
  have h4 : impossibleEdges 4 = 14 := rfl
  have h5 : impossibleEdges 5 = 2 := rfl
  norm_num [cm3,h0,h1,h2,h3,h4,h5]

theorem impossible_minor :
    ((edgeGram (tetrahedron impossibleEdges)).submatrix
      (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc).det = -19 := by
  rw [det_fin_two]
  change ((3 + 3 - 0) / 2 : ℝ) * ((15 + 15 - 0) / 2) -
    ((3 + 15 - 2) / 2) * ((15 + 3 - 2) / 2) = -19
  norm_num

theorem impossible_unrealizable (x : Fin 4 → E) :
    ¬ Realizes (tetrahedron impossibleEdges) x := by
  intro h
  have hn := (h.posSemidef.submatrix (Fin.castSucc : Fin 2 → Fin 3)).det_nonneg
  rw [impossible_minor] at hn
  norm_num at hn

theorem positive_volume_insufficient :
    (∀ i, 0 < impossibleEdges i) ∧
    simplexVolumeSqN (tetrahedron impossibleEdges) = 55 / 36 ∧
    ¬ (edgeGram (tetrahedron impossibleEdges)).PosSemidef := by
  refine ⟨impossible_positive, ?_, ?_⟩
  · rw [volume_tetrahedron, impossible_cubic]
    norm_num
  · intro h
    obtain ⟨x,hx⟩ := realizable_iff_posSemidef.mpr h
    exact impossible_unrealizable x hx

end

end RecognitionPhysics.Geometry.CayleyMengerN
