import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ThreeVectorDeterminant
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SmallKernelCase

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem shifted_orthogonality_residual {B : Type*} [Fintype B]
    (M : Operator B) (t : ℂ) (x z : B → ℂ)
    (h : star (M *ᵥ x - t • x) ⬝ᵥ z = 0) :
    star x ⬝ᵥ (star t • z - Mᴴ *ᵥ z) = 0 := by
  have he : star (M *ᵥ x) ⬝ᵥ z - star t * (star x ⬝ᵥ z) = 0 := by
    simpa only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul] using h
  rw [dotProduct_sub, dotProduct_smul, adjoint_dotProduct]
  change star t * (star x ⬝ᵥ z) - star (M *ᵥ x) ⬝ᵥ z = 0
  exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

theorem two_vector_span_orthogonality {B : Type*} [Fintype B]
    (e f r x : B → ℂ) (he : star e ⬝ᵥ r = 0) (hf : star f ⬝ᵥ r = 0)
    (hx : ∃ a b : ℂ, x = a • e + b • f) : star x ⬝ᵥ r = 0 := by
  obtain ⟨a, b, rfl⟩ := hx
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct,
    he, hf, smul_zero, add_zero]

theorem one_vector_span_orthogonality {B : Type*} [Fintype B]
    (g r x : B → ℂ) (hg : star g ⬝ᵥ r = 0)
    (hx : ∃ a : ℂ, x = a • g) : star x ⬝ᵥ r = 0 := by
  obtain ⟨a, rfl⟩ := hx
  simp only [star_smul, smul_dotProduct, hg, smul_zero]

theorem PPT.independent_schur_kernel_common_product
    {X : Bipartite (Fin 2) (Fin 3)} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (e f g : Fin 3 → ℂ) (hb : threeVectorDet e f g ≠ 0)
    (hplus : ∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
      ∃ a b : ℂ, x = a • e + b • f)
    (hminus : ∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
      ∃ a : ℂ, x = a • g) :
    ∃ u : Fin 2 → ℂ, ∃ v : Fin 3 → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  let M := localBlock X 0 1
  obtain ⟨t, z, hz, he, hf, hg⟩ := shifted_three_vectors_common_orthogonal
    (M *ᵥ e) (M *ᵥ f) (Mᴴ *ᵥ g) e f g hb
  have hre := shifted_orthogonality_residual M t e z he
  have hrf := shifted_orthogonality_residual M t f z hf
  have hrg : star g ⬝ᵥ (t • z - M *ᵥ z) = 0 := by
    simpa only [star_star, Matrix.conjTranspose_conjTranspose] using
      shifted_orthogonality_residual Mᴴ (star t) g z hg
  have hconstraints :
      (∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
        star x ⬝ᵥ (star t • z - (localBlock X 0 1)ᴴ *ᵥ z) = 0) ∧
      (∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
        star x ⬝ᵥ (star (star t) • z - localBlock X 0 1 *ᵥ z) = 0) := by
    constructor
    · intro x hx
      exact two_vector_span_orthogonality e f _ x hre hrf (hplus x hx)
    · intro x hx
      simpa only [star_star] using
        one_vector_span_orthogonality g _ x hrg (hminus x hx)
  obtain ⟨hr, ht⟩ := (hX.normalized_common_range_iff_kernel_orthogonal h0 (star t) z).mpr
    hconstraints
  refine ⟨fun a => if a = 0 then 1 else star t, z, ?_, hr, ht⟩
  intro hzero
  apply hz
  funext j
  have h := congr_fun hzero (0, j)
  simpa [productVector] using h

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
