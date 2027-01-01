import RecognitionPhysics.Derivation.Foundation.SpatialRotationBracket
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Pointing in a finite set of directions

The hypotheses appear in PointingMemory. A three-dimensional
construction supplies a witness to the same requirements.
-/

namespace RecognitionPhysics.Derivation.Foundation.SpatialOrientationMemory

open Matrix SpatialRotationBracket
open scoped BigOperators
noncomputable section

def IsUnit {D : ℕ} (x : Direction D) : Prop := x ⬝ᵥ x = 1

structure PointingMemory (D : ℕ) where
  encode : Direction D → Direction 3
  unit : ∀ x, IsUnit x → IsUnit (encode x)
  antipode : ∀ x, IsUnit x → encode (-x) = -encode x
  covariance : ∀ R : Matrix (Fin D) (Fin D) ℝ, IsProperRotation R →
    ∀ x y, IsUnit x → IsUnit y →
      encode (R *ᵥ x) ⬝ᵥ encode (R *ᵥ y) = encode x ⬝ᵥ encode y
  settings : Fin 3 → Direction D
  setting_unit : ∀ j, IsUnit (settings j)
  tomography : Matrix.det (fun i j : Fin 3 => encode (settings j) i) ≠ 0

theorem frame_unit (D : ℕ) (i : Fin D) : IsUnit (frame D i) := by
  simp only [IsUnit, frame, Pi.basisFun_apply, single_dotProduct]
  simp

theorem rotation_unit {D : ℕ} (R : Matrix (Fin D) (Fin D) ℝ)
    (hR : IsProperRotation R) (x : Direction D) (hx : IsUnit x) :
    IsUnit (R *ᵥ x) := by
  change (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = 1
  rw [dotProduct_mulVec, Matrix.vecMul_mulVec, hR.1, Matrix.vecMul_one]
  exact hx

private theorem third_axis {D : ℕ} (hD : 3 ≤ D) (i j : Fin D) :
    ∃ k : Fin D, k ≠ i ∧ k ≠ j := by
  classical
  by_contra h
  have hcover : ∀ k : Fin D, k = i ∨ k = j := by
    intro k
    by_contra hk
    exact h ⟨k, by tauto, by tauto⟩
  have hall : (Finset.univ : Finset (Fin D)) = {i,j} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcover k
  have hc : D ≤ 2 := by
    calc
      D = (Finset.univ : Finset (Fin D)).card := by simp
      _ = ({i,j} : Finset (Fin D)).card := congrArg Finset.card hall
      _ ≤ 2 := Finset.card_le_two
  omega

theorem frame_images_orthogonal {D : ℕ} (P : PointingMemory D)
    (hD : 3 ≤ D) (i j : Fin D) (hij : i ≠ j) :
    P.encode (frame D i) ⬝ᵥ P.encode (frame D j) = 0 := by
  obtain ⟨k,hki,hkj⟩ := third_axis hD i j
  have hfix : halfTurn j k *ᵥ frame D i = frame D i := by
    rw [halfTurn_frame]
    simp [SpatialAlternatingResponse.halfTurnSign, hij, Ne.symm hki]
  have hneg : halfTurn j k *ᵥ frame D j = -frame D j := by
    rw [halfTurn_frame]
    simp [SpatialAlternatingResponse.halfTurnSign]
  have h := P.covariance (halfTurn j k) (halfTurn_proper j k hkj.symm)
    (frame D i) (frame D j) (frame_unit D i) (frame_unit D j)
  rw [hfix, hneg, P.antipode _ (frame_unit D j), dotProduct_neg] at h
  linarith

theorem dimension_le_three {D : ℕ} (P : PointingMemory D) : D ≤ 3 := by
  by_cases hD : 3 ≤ D
  · have ho : Orthonormal ℝ
        (fun i : Fin D => (WithLp.toLp 2 (P.encode (frame D i)) :
          EuclideanSpace ℝ (Fin 3))) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [EuclideanSpace.inner_toLp_toLp]
      simp only [star_trivial]
      by_cases hij : i = j
      · subst j
        simpa only [if_pos rfl] using P.unit _ (frame_unit D i)
      · rw [if_neg hij, dotProduct_comm]
        exact frame_images_orthogonal P hD i j hij
    simpa using ho.linearIndependent.fintype_card_le_finrank
  · omega

private theorem no_zero (P : PointingMemory 0) : False := by
  have h := P.setting_unit 0
  norm_num [IsUnit, dotProduct] at h

private theorem unit_one_cases (x : Direction 1) (hx : IsUnit x) :
    x = frame 1 0 ∨ x = -frame 1 0 := by
  have hsq : (x 0) ^ 2 = 1 := by
    simpa [IsUnit, dotProduct, Fin.sum_univ_succ, pow_two] using hx
  rcases sq_eq_one_iff.mp hsq with h | h
  · left
    funext i
    fin_cases i
    simpa [frame, Pi.basisFun_apply] using h
  · right
    funext i
    fin_cases i
    simpa [frame, Pi.basisFun_apply] using h

private theorem no_one (P : PointingMemory 1) : False := by
  have hcol (j : Fin 3) :
      P.encode (P.settings j) = P.encode (frame 1 0) ∨
      P.encode (P.settings j) = -P.encode (frame 1 0) := by
    rcases unit_one_cases (P.settings j) (P.setting_unit j) with h | h
    · exact Or.inl (congrArg P.encode h)
    · exact Or.inr ((congrArg P.encode h).trans (P.antipode _ (frame_unit 1 0)))
  apply P.tomography
  rcases hcol 0 with h0 | h0 <;>
    rcases hcol 1 with h1 | h1 <;>
    rcases hcol 2 with h2 | h2 <;>
    simp only [Matrix.det_fin_three, h0, h1, h2, Pi.neg_apply] <;> ring

def quarter : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,0]

theorem quarter_proper : IsProperRotation quarter := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarter, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  · norm_num [quarter, Matrix.det_fin_two]

theorem quarter_twice (x : Direction 2) : quarter *ᵥ (quarter *ᵥ x) = -x := by
  funext i
  fin_cases i <;> simp [quarter, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem no_two (P : PointingMemory 2) : False := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => P.encode (P.settings j) i
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => P.encode (quarter *ᵥ P.settings j) i
  have ha : A.det ≠ 0 := P.tomography
  have hg : B.transpose * B = A.transpose * A := by
    ext i j
    change P.encode (quarter *ᵥ P.settings i) ⬝ᵥ
        P.encode (quarter *ᵥ P.settings j) =
      P.encode (P.settings i) ⬝ᵥ P.encode (P.settings j)
    exact P.covariance quarter quarter_proper _ _
      (P.setting_unit i) (P.setting_unit j)
  have hb : B.det ≠ 0 := by
    intro hb0
    have hd := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
      Matrix.det_transpose, hb0, zero_mul] at hd
    exact (mul_ne_zero ha ha) hd.symm
  have hs : B.transpose * A = -(A.transpose * B) := by
    ext i j
    change P.encode (quarter *ᵥ P.settings i) ⬝ᵥ P.encode (P.settings j) =
      -(P.encode (P.settings i) ⬝ᵥ P.encode (quarter *ᵥ P.settings j))
    have h := P.covariance quarter quarter_proper
      (P.settings i) (quarter *ᵥ P.settings j) (P.setting_unit i)
      (rotation_unit quarter quarter_proper _ (P.setting_unit j))
    rw [quarter_twice, P.antipode _ (P.setting_unit j), dotProduct_neg] at h
    linarith
  have hd := congrArg Matrix.det hs
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg,
    Matrix.det_mul, Matrix.det_transpose] at hd
  norm_num at hd
  have hz : A.det * B.det = 0 := by nlinarith
  exact (mul_ne_zero ha hb) hz

theorem dimension_three {D : ℕ} (P : PointingMemory D) : D = 3 := by
  have hle := dimension_le_three P
  interval_cases D
  · exact (no_zero P).elim
  · exact (no_one P).elim
  · exact (no_two P).elim
  · rfl

def standardThree : PointingMemory 3 where
  encode := id
  unit := fun _ hx => hx
  antipode := fun _ _ => rfl
  covariance := by
    intro R hR x y _ _
    change (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y
    rw [dotProduct_mulVec, Matrix.vecMul_mulVec, hR.1, Matrix.vecMul_one]
  settings := frame 3
  setting_unit := frame_unit 3
  tomography := by
    change Matrix.det (fun i j : Fin 3 => frame 3 j i) ≠ 0
    have hm : (fun i j : Fin 3 => frame 3 j i) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [frame, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hm, Matrix.det_one]
    norm_num

theorem criterion_nonvacuous : Nonempty (PointingMemory 3) := ⟨standardThree⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialOrientationMemory
