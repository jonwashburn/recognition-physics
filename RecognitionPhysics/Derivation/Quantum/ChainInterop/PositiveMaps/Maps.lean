import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

def partialTransposeLeft {A B : Type*} (X : Bipartite A B) : Bipartite A B :=
  fun i j => X (j.1, i.2) (i.1, j.2)

@[simp] theorem partialTransposeLeft_involutive {A B : Type*} (X : Bipartite A B) :
    partialTransposeLeft (partialTransposeLeft X) = X := rfl

theorem partialTransposeLeft_eq {A B : Type*} (X : Bipartite A B) :
    partialTransposeLeft X = (partialTranspose X).transpose := rfl

theorem PPT.left_positive {A B : Type*} [Fintype A] [Fintype B]
    {X : Bipartite A B} (h : PPT X) : (partialTransposeLeft X).PosSemidef := by
  rw [partialTransposeLeft_eq]
  exact h.2.transpose

@[simp] theorem amplify_add {A B R : Type*} (Φ Ψ : OperatorMap A B)
    (X : Bipartite A R) : amplify (Φ + Ψ) X = amplify Φ X + amplify Ψ X := rfl

@[simp] theorem amplify_comp {A B C R : Type*}
    (Φ : OperatorMap A B) (Ψ : OperatorMap B C) (X : Bipartite A R) :
    amplify (Ψ.comp Φ) X = amplify Ψ (amplify Φ X) := rfl

@[simp] theorem amplify_comp_transpose {A B R : Type*}
    (Φ : OperatorMap A B) (X : Bipartite A R) :
    amplify (Φ.comp (transposeMap A)) X = amplify Φ (partialTransposeLeft X) := rfl

theorem IsDecomposable.preservesPPT {A B : Type*} [Fintype A]
    {Φ : OperatorMap A B} (hΦ : IsDecomposable Φ)
    (n : ℕ) {X : Bipartite A (Fin n)} (hX : PPT X) :
    (amplify Φ X).PosSemidef := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hΦ
  rw [amplify_add, amplify_comp_transpose]
  exact (hP n X hX.1).add (hQ n (partialTransposeLeft X) hX.left_positive)

theorem not_decomposable_of_PPT_detection {A B : Type*} [Fintype A]
    {Φ : OperatorMap A B} (n : ℕ) {X : Bipartite A (Fin n)}
    (hX : PPT X) (hneg : ¬(amplify Φ X).PosSemidef) : ¬IsDecomposable Φ :=
  fun h => hneg (h.preservesPPT n hX)

@[simp] theorem amplify_id {A R : Type*} (X : Bipartite A R) :
    amplify (LinearMap.id : OperatorMap A A) X = X := rfl

theorem identity_completelyPositive (A : Type*) :
    IsCompletelyPositive (LinearMap.id : OperatorMap A A) :=
  fun _ _ h => h

theorem identity_channel (A : Type*) [Fintype A] :
    IsChannel (LinearMap.id : OperatorMap A A) :=
  ⟨identity_completelyPositive A, fun _ => rfl⟩

def ReferenceRecoverable {A B : Type*} [Fintype A] [Fintype B]
    (Φ : OperatorMap A B) : Prop :=
  ∃ Ψ : OperatorMap B A, IsChannel Ψ ∧
    ∀ n : ℕ, ∀ X : Bipartite A (Fin n), amplify Ψ (amplify Φ X) = X

theorem identity_referenceRecoverable (A : Type*) [Fintype A] :
    ReferenceRecoverable (LinearMap.id : OperatorMap A A) :=
  ⟨LinearMap.id, identity_channel A, fun _ _ => rfl⟩

theorem no_recovery_dimension_product_cap :
    ¬(∀ d e : ℕ, 2 ≤ d → 2 ≤ e →
      ∀ Φ : OperatorMap (Fin d) (Fin e), IsChannel Φ → ReferenceRecoverable Φ →
        d * e ≤ 6) := by
  intro h
  have h9 := h 3 3 (by norm_num) (by norm_num) LinearMap.id
    (identity_channel _) (identity_referenceRecoverable _)
  norm_num at h9

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
