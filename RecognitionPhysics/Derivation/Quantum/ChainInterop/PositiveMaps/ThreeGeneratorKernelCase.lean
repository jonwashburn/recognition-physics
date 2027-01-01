import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.IndependentKernelCase

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem normalized_vertical_range_of_schur_range {B : Type*}
    [Fintype B] [DecidableEq B]
    (X : Bipartite (Fin 2) B) (h0 : localBlock X 0 0 = 1) (z : B → ℂ)
    (hy : ∃ y, (localBlock X 1 1 - localBlock X 1 0 * localBlock X 0 1) *ᵥ y = z) :
    ∃ w, X *ᵥ w = productVector (fun a => if a = 0 then 0 else 1) z := by
  obtain ⟨y, hy⟩ := hy
  refine ⟨localLift 0 (-(localBlock X 0 1 *ᵥ y)) + localLift 1 y, ?_⟩
  ext ⟨a,b⟩
  fin_cases a
  · simp [Matrix.mulVec_add, mulVec_localLift, h0, productVector]
  · have heq : localBlock X 1 0 *ᵥ (-(localBlock X 0 1 *ᵥ y)) +
        localBlock X 1 1 *ᵥ y = z := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hy
      rw [Matrix.mulVec_neg]
      linear_combination hy
    simpa [Matrix.mulVec_add, mulVec_localLift, productVector] using congrFun heq b

theorem PPT.vertical_common_range_of_kernel_orthogonal {B : Type*}
    [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (z : B → ℂ)
    (hp : ∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
      star x ⬝ᵥ z = 0)
    (hm : ∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
      star x ⬝ᵥ z = 0) :
    (∃ w, X *ᵥ w = productVector (fun a => if a = 0 then 0 else 1) z) ∧
    (∃ w, partialTransposeLeft X *ᵥ w =
      productVector (star (fun a => if a = 0 then 0 else 1)) z) := by
  obtain ⟨hsp, hsm⟩ := hX.normalized_schur_positivities h0
  have hrp := (hermitian_range_iff_kernel_orthogonal _ hsp.1 z).mpr hp
  have hrm := (hermitian_range_iff_kernel_orthogonal _ hsm.1 z).mpr hm
  have h10 := (localBlock_adjoint hX.1.1 0 1).symm
  constructor
  · apply normalized_vertical_range_of_schur_range X h0 z
    simpa only [h10] using hrp
  · have h0T : localBlock (partialTransposeLeft X) 0 0 = 1 := by
      simpa only [localBlock_leftTranspose] using h0
    have hstar : star (fun a : Fin 2 => if a = 0 then (0 : ℂ) else 1) =
        (fun a => if a = 0 then 0 else 1) := by
      ext a
      fin_cases a <;> simp
    rw [hstar]
    apply normalized_vertical_range_of_schur_range (partialTransposeLeft X) h0T z
    simpa only [localBlock_leftTranspose, h10] using hrm

theorem PPT.three_generator_schur_kernel_common_product
    {X : Bipartite (Fin 2) (Fin 3)} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (e f g : Fin 3 → ℂ)
    (hplus : ∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
      ∃ a b : ℂ, x = a • e + b • f)
    (hminus : ∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
      ∃ a : ℂ, x = a • g) :
    ∃ u : Fin 2 → ℂ, ∃ v : Fin 3 → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  by_cases hd : threeVectorDet e f g = 0
  · obtain ⟨z, hz, he, hf, hg⟩ := threeVectorDet_zero_common_orthogonal e f g hd
    have hp : ∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
        star x ⬝ᵥ z = 0 := by
      intro x hx
      exact two_vector_span_orthogonality e f z x he hf (hplus x hx)
    have hm : ∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
        star x ⬝ᵥ z = 0 := by
      intro x hx
      exact one_vector_span_orthogonality g z x hg (hminus x hx)
    obtain ⟨hr, ht⟩ := hX.vertical_common_range_of_kernel_orthogonal h0 z hp hm
    refine ⟨fun a => if a = 0 then 0 else 1, z, ?_, hr, ht⟩
    intro heq
    apply hz
    funext j
    simpa [productVector] using congrFun heq (1,j)
  · exact hX.independent_schur_kernel_common_product h0 e f g hd hplus hminus

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
