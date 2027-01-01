import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ThreeGeneratorKernelCase

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem submodule_one_generator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) [Module.Finite ℂ S] (hd : Module.finrank ℂ S ≤ 1) :
    ∃ g : V, ∀ x ∈ S, ∃ a : ℂ, x = a • g := by
  have hk : Module.finrank ℂ S = 0 ∨ Module.finrank ℂ S = 1 := by omega
  rcases hk with hk | hk
  · have hS : S = ⊥ := Submodule.finrank_eq_zero.mp hk
    refine ⟨0, ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa only [hS, Submodule.mem_bot] using hx
    exact ⟨0, by simp [hx0]⟩
  · let b := Module.finBasisOfFinrankEq ℂ S hk
    refine ⟨(b 0 : V), ?_⟩
    intro x hx
    refine ⟨b.repr ⟨x,hx⟩ 0, ?_⟩
    have he := congrArg (fun y : S => (y : V)) (b.sum_repr ⟨x,hx⟩)
    simpa only [Fin.sum_univ_one, Submodule.coe_smul] using he.symm

theorem submodule_two_generators {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) [Module.Finite ℂ S] (hd : Module.finrank ℂ S ≤ 2) :
    ∃ e f : V, ∀ x ∈ S, ∃ a b : ℂ, x = a • e + b • f := by
  by_cases hk : Module.finrank ℂ S ≤ 1
  · obtain ⟨e, he⟩ := submodule_one_generator S hk
    refine ⟨e, 0, ?_⟩
    intro x hx
    obtain ⟨a, ha⟩ := he x hx
    exact ⟨a, 0, by simpa only [smul_zero, add_zero] using ha⟩
  · have hk2 : Module.finrank ℂ S = 2 := by omega
    let b := Module.finBasisOfFinrankEq ℂ S hk2
    refine ⟨(b 0 : V), (b 1 : V), ?_⟩
    intro x hx
    refine ⟨b.repr ⟨x,hx⟩ 0, b.repr ⟨x,hx⟩ 1, ?_⟩
    have he := congrArg (fun y : S => (y : V)) (b.sum_repr ⟨x,hx⟩)
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] using he.symm

theorem PPT.schur_kernel_two_one_common_product
    {X : Bipartite (Fin 2) (Fin 3)} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hp : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) ≤ 2)
    (hm : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) ≤ 1) :
    ∃ u : Fin 2 → ℂ, ∃ v : Fin 3 → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  obtain ⟨e, f, hef⟩ := submodule_two_generators _ hp
  obtain ⟨g, hg⟩ := submodule_one_generator _ hm
  apply hX.three_generator_schur_kernel_common_product h0
    (WithLp.ofLp e) (WithLp.ofLp f) (WithLp.ofLp g)
  · intro x hx
    have hk : WithLp.toLp 2 x ∈ LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1)) := by
      change Matrix.toEuclideanLin _ (WithLp.toLp 2 x) = 0
      simp only [Matrix.toEuclideanLin_apply, hx, WithLp.toLp_zero]
    obtain ⟨a, b, hab⟩ := hef (WithLp.toLp 2 x) hk
    refine ⟨a, b, ?_⟩
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp hab
  · intro x hx
    have hk : WithLp.toLp 2 x ∈ LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ)) := by
      change Matrix.toEuclideanLin _ (WithLp.toLp 2 x) = 0
      simp only [Matrix.toEuclideanLin_apply, hx, WithLp.toLp_zero]
    obtain ⟨a, ha⟩ := hg (WithLp.toLp 2 x) hk
    refine ⟨a, ?_⟩
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_smul] using congrArg WithLp.ofLp ha

theorem PPT.left {A B : Type*} [Fintype A] [Fintype B]
    {X : Bipartite A B} (hX : PPT X) : PPT (partialTransposeLeft X) := by
  refine ⟨hX.left_positive, ?_⟩
  change X.transpose.PosSemidef
  exact hX.1.transpose

theorem PPT.schur_kernel_one_two_common_product
    {X : Bipartite (Fin 2) (Fin 3)} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hp : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) ≤ 1)
    (hm : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) ≤ 2) :
    ∃ u : Fin 2 → ℂ, ∃ v : Fin 3 → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  have h0T : localBlock (partialTransposeLeft X) 0 0 = 1 := by
    simpa only [localBlock_leftTranspose] using h0
  have h10 : localBlock X 1 0 = (localBlock X 0 1)ᴴ :=
    (localBlock_adjoint hX.1.1 0 1).symm
  have hpT : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock (partialTransposeLeft X) 1 1 -
        (localBlock (partialTransposeLeft X) 0 1)ᴴ *
          localBlock (partialTransposeLeft X) 0 1))) ≤ 2 := by
    simp only [localBlock_leftTranspose]
    rw [h10, Matrix.conjTranspose_conjTranspose]
    exact hm
  have hmT : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock (partialTransposeLeft X) 1 1 -
        localBlock (partialTransposeLeft X) 0 1 *
          (localBlock (partialTransposeLeft X) 0 1)ᴴ))) ≤ 1 := by
    simp only [localBlock_leftTranspose]
    rw [h10, Matrix.conjTranspose_conjTranspose]
    exact hp
  obtain ⟨u, v, hne, hr, ht⟩ := hX.left.schur_kernel_two_one_common_product h0T hpT hmT
  refine ⟨star u, v, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    funext i
    have hi := congrFun heq i
    change star (u i.1) * v i.2 = 0 at hi
    rcases mul_eq_zero.mp hi with hu | hv
    · simp only [productVector, star_eq_zero.mp hu, zero_mul, Pi.zero_apply]
    · simp only [productVector, hv, mul_zero, Pi.zero_apply]
  · simpa only [partialTransposeLeft_involutive] using ht
  · simpa only [star_star] using hr

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
