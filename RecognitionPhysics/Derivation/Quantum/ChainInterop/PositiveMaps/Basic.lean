import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

abbrev Operator (A : Type*) := Matrix A A ℂ
abbrev Bipartite (A B : Type*) := Operator (A × B)

def pure {A : Type*} (v : A → ℂ) : Operator A := Matrix.vecMulVec v (star v)

def productVector {A B : Type*} (v : A → ℂ) (w : B → ℂ) : A × B → ℂ :=
  fun i => v i.1 * w i.2

def Separable {A B : Type*} (R : Bipartite A B) : Prop :=
  ∃ n : ℕ, ∃ v : Fin n → A → ℂ, ∃ w : Fin n → B → ℂ,
    R = ∑ l, pure (productVector (v l) (w l))

def partialTranspose {A B : Type*} (R : Bipartite A B) : Bipartite A B :=
  fun i j => R (i.1, j.2) (j.1, i.2)

def PPT {A B : Type*} (R : Bipartite A B) : Prop :=
  R.PosSemidef ∧ (partialTranspose R).PosSemidef

def Density {A : Type*} [Fintype A] (R : Operator A) : Prop :=
  R.PosSemidef ∧ Matrix.trace R = 1

theorem pure_positive {A : Type*} [Fintype A] (v : A → ℂ) :
    (pure v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v

@[simp] theorem partialTranspose_involutive {A B : Type*} (R : Bipartite A B) :
    partialTranspose (partialTranspose R) = R := rfl

@[simp] theorem partialTranspose_pure_product {A B : Type*}
    (v : A → ℂ) (w : B → ℂ) :
    partialTranspose (pure (productVector v w)) = pure (productVector v (star w)) := by
  ext i j
  simp only [partialTranspose, pure, productVector, Matrix.vecMulVec_apply,
    Pi.star_apply, StarMul.star_mul, star_star]
  ring

theorem separable_positive {A B : Type*} [Fintype A] [Fintype B]
    {R : Bipartite A B} (h : Separable R) : R.PosSemidef := by
  obtain ⟨n, v, w, rfl⟩ := h
  exact Matrix.posSemidef_sum _ (fun _ _ => pure_positive _)

theorem separable_partialTranspose_positive {A B : Type*} [Fintype A] [Fintype B]
    {R : Bipartite A B} (h : Separable R) : (partialTranspose R).PosSemidef := by
  obtain ⟨n, v, w, rfl⟩ := h
  have he : partialTranspose (∑ l, pure (productVector (v l) (w l))) =
      ∑ l, pure (productVector (v l) (star (w l))) := by
    ext i j
    simp only [partialTranspose, pure, productVector, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, StarMul.star_mul, star_star]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  exact Matrix.posSemidef_sum _ (fun _ _ => pure_positive _)

theorem separable_PPT {A B : Type*} [Fintype A] [Fintype B]
    {R : Bipartite A B} (h : Separable R) : PPT R :=
  ⟨separable_positive h, separable_partialTranspose_positive h⟩

abbrev OperatorMap (A B : Type*) := Operator A →ₗ[ℂ] Operator B

def IsPositive {A B : Type*} (Φ : OperatorMap A B) : Prop :=
  ∀ X, X.PosSemidef → (Φ X).PosSemidef

def amplify {A B R : Type*} (Φ : OperatorMap A B) (X : Bipartite A R) : Bipartite B R :=
  fun i j => Φ (fun a b => X (a, i.2) (b, j.2)) i.1 j.1

def IsCompletelyPositive {A B : Type*} (Φ : OperatorMap A B) : Prop :=
  ∀ n : ℕ, ∀ X : Bipartite A (Fin n), X.PosSemidef → (amplify Φ X).PosSemidef

def transposeMap (A : Type*) : OperatorMap A A where
  toFun := Matrix.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def IsCompletelyCopositive {A B : Type*} (Φ : OperatorMap A B) : Prop :=
  IsCompletelyPositive (Φ.comp (transposeMap A))

def IsDecomposable {A B : Type*} (Φ : OperatorMap A B) : Prop :=
  ∃ P Q : OperatorMap A B, IsCompletelyPositive P ∧ IsCompletelyPositive Q ∧
    Φ = P + Q.comp (transposeMap A)

def TracePreserving {A B : Type*} [Fintype A] [Fintype B]
    (Φ : OperatorMap A B) : Prop := ∀ X, Matrix.trace (Φ X) = Matrix.trace X

def IsChannel {A B : Type*} [Fintype A] [Fintype B] (Φ : OperatorMap A B) : Prop :=
  IsCompletelyPositive Φ ∧ TracePreserving Φ

def AllPositiveMapsDecomposable (d e : ℕ) : Prop :=
  ∀ Φ : OperatorMap (Fin d) (Fin e), IsPositive Φ → IsDecomposable Φ

def PPTComplete (d e : ℕ) : Prop :=
  ∀ X : Bipartite (Fin d) (Fin e), PPT X → Separable X

def PositiveMapBoundaryTarget : Prop :=
  ∀ d e : ℕ, 2 ≤ d → 2 ≤ e → (AllPositiveMapsDecomposable d e ↔ d * e ≤ 6)

def PPTBoundaryTarget : Prop :=
  ∀ d e : ℕ, 2 ≤ d → 2 ≤ e → (PPTComplete d e ↔ d * e ≤ 6)

def HigherDimensionalWitnessTarget : Prop :=
  (∃ X : Bipartite (Fin 3) (Fin 3), Density X ∧ PPT X ∧ ¬Separable X) ∧
  (∃ X : Bipartite (Fin 2) (Fin 4), Density X ∧ PPT X ∧ ¬Separable X)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
