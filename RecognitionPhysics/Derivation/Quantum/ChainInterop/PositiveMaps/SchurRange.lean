import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.NormalBlock

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem localLift_decomposition {B : Type*} (w : Fin 2 × B → ℂ) :
    w = localLift 0 (fun b => w (0,b)) + localLift 1 (fun b => w (1,b)) := by
  ext ⟨a,b⟩
  fin_cases a <;> simp [localLift]

theorem mulVec_two_blocks {B : Type*} [Fintype B]
    (X : Bipartite (Fin 2) B) (w : Fin 2 × B → ℂ) (a : Fin 2) (b : B) :
    (X *ᵥ w) (a,b) =
      (localBlock X a 0 *ᵥ fun j => w (0,j)) b +
      (localBlock X a 1 *ᵥ fun j => w (1,j)) b := by
  conv_lhs => rw [localLift_decomposition w]
  simp only [Matrix.mulVec_add, Pi.add_apply, mulVec_localLift]

theorem normalized_product_range_iff {B : Type*} [Fintype B] [DecidableEq B]
    (X : Bipartite (Fin 2) B) (h0 : localBlock X 0 0 = 1)
    (t : ℂ) (z : B → ℂ) :
    (∃ w, X *ᵥ w = productVector (fun a => if a = 0 then 1 else t) z) ↔
    ∃ y, (localBlock X 1 1 - localBlock X 1 0 * localBlock X 0 1) *ᵥ y =
      t • z - localBlock X 1 0 *ᵥ z := by
  constructor
  · rintro ⟨w, hw⟩
    have hfirst : (fun b => w (0,b)) +
        localBlock X 0 1 *ᵥ (fun b => w (1,b)) = z := by
      ext b
      simpa [mulVec_two_blocks, h0, productVector] using congrFun hw (0,b)
    have hsecond : localBlock X 1 0 *ᵥ (fun b => w (0,b)) +
        localBlock X 1 1 *ᵥ (fun b => w (1,b)) = t • z := by
      ext b
      simpa [mulVec_two_blocks, productVector] using congrFun hw (1,b)
    have hsolve : (fun b => w (0,b)) =
        z - localBlock X 0 1 *ᵥ (fun b => w (1,b)) :=
      eq_sub_of_add_eq hfirst
    refine ⟨fun b => w (1,b), ?_⟩
    rw [hsolve, Matrix.mulVec_sub] at hsecond
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    linear_combination hsecond
  · rintro ⟨y, hy⟩
    refine ⟨localLift 0 (z - localBlock X 0 1 *ᵥ y) + localLift 1 y, ?_⟩
    ext ⟨a,b⟩
    fin_cases a
    · simp [Matrix.mulVec_add, mulVec_localLift, h0, productVector]
    · have heq : localBlock X 1 0 *ᵥ (z - localBlock X 0 1 *ᵥ y) +
          localBlock X 1 1 *ᵥ y = t • z := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hy
        rw [Matrix.mulVec_sub]
        linear_combination hy
      simpa [Matrix.mulVec_add, mulVec_localLift, productVector] using congrFun heq b

theorem normalized_common_product_range_iff {B : Type*}
    [Fintype B] [DecidableEq B]
    (X : Bipartite (Fin 2) B) (h0 : localBlock X 0 0 = 1)
    (t : ℂ) (z : B → ℂ) :
    ((∃ w, X *ᵥ w = productVector (fun a => if a = 0 then 1 else t) z) ∧
      (∃ w, partialTransposeLeft X *ᵥ w =
        productVector (star (fun a => if a = 0 then 1 else t)) z)) ↔
    ((∃ y, (localBlock X 1 1 - localBlock X 1 0 * localBlock X 0 1) *ᵥ y =
        t • z - localBlock X 1 0 *ᵥ z) ∧
      (∃ y, (localBlock X 1 1 - localBlock X 0 1 * localBlock X 1 0) *ᵥ y =
        star t • z - localBlock X 0 1 *ᵥ z)) := by
  have hstar : star (fun a : Fin 2 => if a = 0 then 1 else t) =
      (fun a => if a = 0 then 1 else star t) := by
    ext a
    fin_cases a <;> simp
  rw [hstar, normalized_product_range_iff X h0]
  have h0T : localBlock (partialTransposeLeft X) 0 0 = 1 := by
    simpa only [localBlock_leftTranspose] using h0
  rw [normalized_product_range_iff (partialTransposeLeft X) h0T]
  simp only [localBlock_leftTranspose]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
