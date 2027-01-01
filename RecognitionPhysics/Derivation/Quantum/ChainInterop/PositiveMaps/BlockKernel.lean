import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.LowDimensionalReduction
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Maps

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def localBlock {A B : Type*} (X : Bipartite A B) (a b : A) : Operator B :=
  fun i j => X (a,i) (b,j)

def localLift {A B : Type*} [DecidableEq A] (a : A) (x : B → ℂ) : A × B → ℂ :=
  fun i => if i.1 = a then x i.2 else 0

@[simp] theorem localBlock_leftTranspose {A B : Type*} (X : Bipartite A B) (a b : A) :
    localBlock (partialTransposeLeft X) a b = localBlock X b a := rfl

theorem mulVec_localLift {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (X : Bipartite A B) (a : A) (x : B → ℂ) (i : A × B) :
    (X *ᵥ localLift a x) i = (localBlock X i.1 a *ᵥ x) i.2 := by
  simp [Matrix.mulVec, dotProduct, localLift, localBlock,
    Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]

theorem quadratic_localLift {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B]
    (X : Bipartite A B) (a : A) (x : B → ℂ) :
    star (localLift a x) ⬝ᵥ (X *ᵥ localLift a x) =
      star x ⬝ᵥ (localBlock X a a *ᵥ x) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  simp_rw [mulVec_localLift]
  simp [localLift, apply_ite, ite_mul, Finset.sum_ite_irrel]

theorem positive_block_kernel {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : Bipartite A B} (hX : X.PosSemidef) (a : A) (x : B → ℂ)
    (hx : localBlock X a a *ᵥ x = 0) : X *ᵥ localLift a x = 0 := by
  apply (hX.dotProduct_mulVec_zero_iff (localLift a x)).mp
  rw [quadratic_localLift, hx, dotProduct_zero]

theorem PPT.block_kernel {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : Bipartite A B} (hX : PPT X) (a : A) (x : B → ℂ)
    (hx : localBlock X a a *ᵥ x = 0) :
    (∀ b, localBlock X b a *ᵥ x = 0) ∧
      (∀ b, localBlock X a b *ᵥ x = 0) := by
  have h0 := positive_block_kernel hX.1 a x hx
  have h1 := positive_block_kernel hX.left_positive a x hx
  constructor
  · intro b
    ext i
    simpa only [Pi.zero_apply, mulVec_localLift] using congrFun h0 (b,i)
  · intro b
    ext i
    simpa only [Pi.zero_apply, mulVec_localLift, localBlock_leftTranspose]
      using congrFun h1 (b,i)

theorem PPT.singular_common_product {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (x : B → ℂ)
    (hx : localBlock X 0 0 *ᵥ x = 0)
    (hc : localBlock X 1 1 *ᵥ x ≠ 0) :
    ∃ u : Fin 2 → ℂ, ∃ v : B → ℂ,
      productVector u v ≠ 0 ∧
      X *ᵥ localLift 1 x = productVector u v ∧
      partialTransposeLeft X *ᵥ localLift 1 x = productVector (star u) v := by
  have hk := hX.block_kernel 0 x hx
  refine ⟨Pi.single 1 1, localBlock X 1 1 *ᵥ x, ?_, ?_, ?_⟩
  · intro hz
    apply hc
    ext b
    simpa [productVector, Pi.single_apply] using congrFun hz (1,b)
  · ext ⟨a,b⟩
    fin_cases a
    · simpa [mulVec_localLift, productVector, Pi.single_apply] using congrFun (hk.2 1) b
    · simp [mulVec_localLift, productVector]
  · ext ⟨a,b⟩
    fin_cases a
    · simpa [mulVec_localLift,
        productVector, Pi.single_apply] using congrFun (hk.1 1) b
    · simp [mulVec_localLift, productVector]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
