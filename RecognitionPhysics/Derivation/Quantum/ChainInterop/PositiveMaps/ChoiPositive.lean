import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiRepresentation
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.LowDimensionalReduction

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def referenceKraus {A B R : Type*} [DecidableEq R] (p : A × B → ℂ) :
    Matrix (B × R) (A × R) ℂ :=
  fun i j => if i.2 = j.2 then p (j.1,i.1) else 0

theorem amplify_mapFromChoi_pure {A B R : Type*}
    [Fintype A] [Fintype R] [DecidableEq R]
    (p : A × B → ℂ) (X : Bipartite A R) :
    amplify (mapFromChoi (pure p)) X =
      referenceKraus p * X * (referenceKraus p)ᴴ := by
  ext ⟨b,r⟩ ⟨d,s⟩
  simp [amplify, mapFromChoi, pure, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, referenceKraus,
    Fintype.sum_prod_type, Finset.sum_mul, apply_ite, mul_ite, ite_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem mapFromChoi_pure_completelyPositive {A B : Type*}
    [Fintype A] [Fintype B] (p : A × B → ℂ) :
    IsCompletelyPositive (mapFromChoi (pure p)) := by
  classical
  intro n X hX
  rw [amplify_mapFromChoi_pure]
  exact hX.mul_mul_conjTranspose_same _

theorem mapFromChoi_sum {A B I : Type*} [Fintype A] [Fintype I]
    (W : I → Bipartite A B) :
    mapFromChoi (∑ k, W k) = ∑ k, mapFromChoi (W k) := by
  ext X b d
  simp only [mapFromChoi, Matrix.sum_apply, LinearMap.sum_apply,
    Finset.sum_mul]
  calc
    (∑ a, ∑ c, ∑ k, W k (a,b) (c,d) * X a c) =
        ∑ a, ∑ k, ∑ c, W k (a,b) (c,d) * X a c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem amplify_sum {A B R I : Type*} [Fintype I]
    (Φ : I → OperatorMap A B) (X : Bipartite A R) :
    amplify (∑ k, Φ k) X = ∑ k, amplify (Φ k) X := by
  ext i j
  simp [amplify, LinearMap.sum_apply, Matrix.sum_apply]

theorem positiveChoi_completelyPositive {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {W : Bipartite A B} (hW : W.PosSemidef) :
    IsCompletelyPositive (mapFromChoi W) := by
  obtain ⟨n,p,rfl⟩ := positive_sum_pure hW
  rw [mapFromChoi_sum]
  intro m X hX
  rw [amplify_sum]
  exact Matrix.posSemidef_sum _ (fun k _ =>
    mapFromChoi_pure_completelyPositive (p k) m X hX)

def diagonalVector (A : Type*) [Fintype A] [DecidableEq A] :
    A × Fin (Fintype.card A) → ℂ :=
  fun i => if i.1 = (Fintype.equivFin A).symm i.2 then 1 else 0

theorem diagonalVector_slice {A : Type*} [Fintype A] [DecidableEq A]
    (a c : A) :
    (fun x y => pure (diagonalVector A)
      (x,Fintype.equivFin A a) (y,Fintype.equivFin A c)) =
      Matrix.single a c (1 : ℂ) := by
  ext x y
  by_cases hx : x = a <;> by_cases hy : y = c <;>
    simp [pure, diagonalVector, Matrix.vecMulVec_apply, Matrix.single,
      ite_and, hx, hy] <;> aesop

theorem choiMatrix_eq_amplify_diagonal {A B : Type*}
    [Fintype A] [DecidableEq A] (Φ : OperatorMap A B) :
    choiMatrix Φ = (amplify Φ (pure (diagonalVector A))).submatrix
      (fun i : A × B => (i.2,Fintype.equivFin A i.1))
      (fun i : A × B => (i.2,Fintype.equivFin A i.1)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change Φ (Matrix.single a c 1) b d =
    Φ (fun x y => pure (diagonalVector A)
      (x,Fintype.equivFin A a) (y,Fintype.equivFin A c)) b d
  rw [diagonalVector_slice]

theorem completelyPositive_positiveChoi {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : OperatorMap A B} (hΦ : IsCompletelyPositive Φ) :
    (choiMatrix Φ).PosSemidef := by
  rw [choiMatrix_eq_amplify_diagonal]
  exact (hΦ (Fintype.card A) _ (pure_positive _)).submatrix _

theorem completelyPositive_iff_positiveChoi {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : OperatorMap A B) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  refine ⟨completelyPositive_positiveChoi, fun h => ?_⟩
  have hc := positiveChoi_completelyPositive h
  rwa [mapFromChoi_choiMatrix] at hc

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
