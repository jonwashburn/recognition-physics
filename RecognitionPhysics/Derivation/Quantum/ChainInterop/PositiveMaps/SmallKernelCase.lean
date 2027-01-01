import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.KernelRange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem small_subspaces_common_orthogonal {B : Type*} [Fintype B]
    (S T : Submodule ℂ (EuclideanSpace ℂ B))
    (F G : EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ B)
    (hd : Module.finrank ℂ S + Module.finrank ℂ T < Fintype.card B) :
    ∃ z : EuclideanSpace ℂ B, z ≠ 0 ∧
      (∀ x ∈ S, inner ℂ (F x) z = 0) ∧ (∀ x ∈ T, inner ℂ (G x) z = 0) := by
  let H := S.map F ⊔ T.map G
  have hdH : Module.finrank ℂ H ≤ Module.finrank ℂ S + Module.finrank ℂ T := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S.map F) (T.map G)
    have hF := Submodule.finrank_map_le F S
    have hG := Submodule.finrank_map_le G T
    dsimp [H]
    omega
  have htop : H ≠ ⊤ := by
    intro heq
    have he : Module.finrank ℂ H = Fintype.card B := by
      rw [heq, finrank_top, finrank_euclideanSpace]
    omega
  have hbot : Hᗮ ≠ ⊥ := by
    intro heq
    exact htop (Submodule.orthogonal_eq_bot_iff.mp heq)
  obtain ⟨z, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨z, hne, ?_, ?_⟩
  · intro x hx
    apply (H.mem_orthogonal z).mp hz (F x)
    exact (show S.map F ≤ H from le_sup_left) ⟨x, hx, rfl⟩
  · intro x hx
    apply (H.mem_orthogonal z).mp hz (G x)
    exact (show T.map G ≤ H from le_sup_right) ⟨x, hx, rfl⟩

theorem adjoint_dotProduct {B : Type*} [Fintype B]
    (M : Operator B) (x z : B → ℂ) :
    star x ⬝ᵥ (Mᴴ *ᵥ z) = star (M *ᵥ x) ⬝ᵥ z := by
  rw [dotProduct_mulVec]
  have he : star x ᵥ* Mᴴ = star (M *ᵥ x) := by
    simpa only [star_star] using Matrix.vecMul_conjTranspose M (star x)
  rw [he]

theorem PPT.small_schur_kernel_common_product {B : Type*}
    [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) < Fintype.card B) :
    ∃ u : Fin 2 → ℂ, ∃ v : B → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  obtain ⟨z, hne, hp, hm⟩ := small_subspaces_common_orthogonal _ _
    (Matrix.toEuclideanLin (localBlock X 0 1))
    (Matrix.toEuclideanLin (localBlock X 0 1)ᴴ) hd
  have hconstraints :
      (∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
        star x ⬝ᵥ ((0 : ℂ) • WithLp.ofLp z - (localBlock X 0 1)ᴴ *ᵥ WithLp.ofLp z) = 0) ∧
      (∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
        star x ⬝ᵥ (star (0 : ℂ) • WithLp.ofLp z - localBlock X 0 1 *ᵥ WithLp.ofLp z) = 0) := by
    constructor
    · intro x hx
      have hk : WithLp.toLp 2 x ∈ LinearMap.ker (Matrix.toEuclideanLin
          (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1)) := by
        change Matrix.toEuclideanLin _ (WithLp.toLp 2 x) = 0
        simp only [Matrix.toEuclideanLin_apply, hx, WithLp.toLp_zero]
      have he := hp (WithLp.toLp 2 x) hk
      have hd : star (localBlock X 0 1 *ᵥ x) ⬝ᵥ WithLp.ofLp z = 0 := by
        simpa [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm] using he
      simpa [adjoint_dotProduct] using hd
    · intro x hx
      have hk : WithLp.toLp 2 x ∈ LinearMap.ker (Matrix.toEuclideanLin
          (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ)) := by
        change Matrix.toEuclideanLin _ (WithLp.toLp 2 x) = 0
        simp only [Matrix.toEuclideanLin_apply, hx, WithLp.toLp_zero]
      have he := hm (WithLp.toLp 2 x) hk
      have hd : star ((localBlock X 0 1)ᴴ *ᵥ x) ⬝ᵥ WithLp.ofLp z = 0 := by
        simpa [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm] using he
      have heq := adjoint_dotProduct (localBlock X 0 1)ᴴ x (WithLp.ofLp z)
      simpa using (show star x ⬝ᵥ (localBlock X 0 1 *ᵥ WithLp.ofLp z) = 0 by
        simpa only [Matrix.conjTranspose_conjTranspose, hd] using heq)
  obtain ⟨hr, ht⟩ := (hX.normalized_common_range_iff_kernel_orthogonal h0 0
    (WithLp.ofLp z)).mpr hconstraints
  refine ⟨fun a => if a = 0 then 1 else 0, WithLp.ofLp z, ?_, hr, ht⟩
  intro he
  apply hne
  apply WithLp.ofLp_injective
  ext b
  simpa [productVector] using congrFun he (0,b)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
