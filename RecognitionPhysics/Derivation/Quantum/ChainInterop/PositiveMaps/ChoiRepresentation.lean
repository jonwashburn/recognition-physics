import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Maps
import Mathlib.Data.Matrix.Basis

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def choiMatrix {A B : Type*} [DecidableEq A] (Φ : OperatorMap A B) : Bipartite A B :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

def mapFromChoi {A B : Type*} [Fintype A] (W : Bipartite A B) : OperatorMap A B where
  toFun X b d := ∑ a, ∑ c, W (a,b) (c,d) * X a c
  map_add' X Y := by
    ext b d
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t X := by
    ext b d
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem mapFromChoi_choiMatrix {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : OperatorMap A B) : mapFromChoi (choiMatrix Φ) = Φ := by
  have hx (X : Operator A) :
      (∑ a, ∑ c, X a c • Matrix.single a c (1 : ℂ)) = X := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single X).symm
  ext X b d
  have h := congrArg (fun Y => Φ Y b d) (hx X)
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  change (∑ a, ∑ c, Φ (Matrix.single a c 1) b d * X a c) = _
  calc
    _ = ∑ a, ∑ c, X a c * Φ (Matrix.single a c 1) b d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      exact mul_comm _ _
    _ = _ := h

theorem choiMatrix_mapFromChoi {A B : Type*} [Fintype A] [DecidableEq A]
    (W : Bipartite A B) : choiMatrix (mapFromChoi W) = W := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [choiMatrix, mapFromChoi, Matrix.single, ite_and]

theorem choiMatrix_injective {A B : Type*} [Fintype A] [DecidableEq A] :
    Function.Injective (choiMatrix : OperatorMap A B → Bipartite A B) := by
  intro Φ Ψ h
  rw [← mapFromChoi_choiMatrix Φ, ← mapFromChoi_choiMatrix Ψ, h]

theorem choiMatrix_add {A B : Type*} [DecidableEq A] (Φ Ψ : OperatorMap A B) :
    choiMatrix (Φ + Ψ) = choiMatrix Φ + choiMatrix Ψ := rfl

theorem choiMatrix_smul {A B : Type*} [DecidableEq A]
    (t : ℂ) (Φ : OperatorMap A B) : choiMatrix (t • Φ) = t • choiMatrix Φ := rfl

theorem choiMatrix_comp_transpose {A B : Type*} [DecidableEq A]
    (Φ : OperatorMap A B) :
    choiMatrix (Φ.comp (transposeMap A)) = partialTransposeLeft (choiMatrix Φ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change Φ ((Matrix.single a c (1 : ℂ)).transpose) b d =
    Φ (Matrix.single c a 1) b d
  rw [Matrix.transpose_single]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
