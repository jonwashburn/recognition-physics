import RecognitionPhysics.Derivation.Quantum.CubeFiniteControlProduct

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactControlBasis
open CubeExactTangentLie CubeFiniteControlProduct CubeExactControlChart Filter
open scoped BigOperators Topology
variable {D : Type*} [CStarAlgebra D] [Nontrivial D] [FiniteDimensional ℝ D]

theorem strict_parameter_of_full_tangent (G : Submonoid D)
    (hfull : ∀ X ∈ skewAdjoint D, X ∈ tangent G) :
    ∃ f : (skewAdjoint.submodule ℝ D) → D,
      f 0 = 1 ∧ (∀ x, f x ∈ G) ∧
        HasStrictFDerivAt f (skewAdjoint.submodule ℝ D).subtypeL 0 := by
  classical
  let T := skewAdjoint.submodule ℝ D
  let b := Module.finBasis ℝ T
  have hh : ∀ i, ∃ γ : ℝ → D, γ 0 = 1 ∧ (∀ t, γ t ∈ G) ∧
      HasStrictDerivAt γ (b i : D) 0 := fun i => hfull (b i : D) (b i).property
  choose γ hγ0 hγG hγd using hh
  let c : Fin (Module.finrank ℝ T) → T →L[ℝ] ℝ :=
    fun i => (b.coord i).toContinuousLinearMap
  let g : Fin (Module.finrank ℝ T) → T → D := fun i x => γ i (c i x)
  let A : Fin (Module.finrank ℝ T) → T →L[ℝ] D := fun i => (c i).smulRight (b i : D)
  have hg0 : ∀ i, g i 0 = 1 := by
    intro i
    dsimp [g]
    rw [(c i).map_zero]
    exact hγ0 i
  have hgG : ∀ i x, g i x ∈ G := fun i x => hγG i (c i x)
  have hgd : ∀ i, HasStrictFDerivAt (g i) (A i) 0 := by
    intro i
    have hγf : HasStrictFDerivAt (γ i)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b i : D)) (c i (0 : T)) := by
      rw [(c i).map_zero]
      exact (hγd i).hasStrictFDerivAt
    have h := hγf.comp (0 : T) (c i).hasStrictFDerivAt
    have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (b i : D)).comp (c i) = A i := by
      ext x
      simp [A]
    rw [he] at h
    exact h
  have hsum : (∑ i, A i) = T.subtypeL := by
    ext x
    have hb := congrArg (fun Y : T => (Y : D)) (b.sum_repr x)
    rw [ContinuousLinearMap.sum_apply]
    change (∑ i, (b.repr x) i • (b i : D)) = (x : D)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hb
  refine ⟨parameterProduct g, parameterProduct_zero g hg0,
    parameterProduct_mem g G hgG, ?_⟩
  rw [← hsum]
  exact parameterProduct_strict g A hg0 hgd

theorem local_reachable_of_full_tangent (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D)
    (hfull : ∀ X ∈ skewAdjoint D, X ∈ tangent G) :
    ∀ᶠ U in 𝓝 (1 : D), U ∈ unitary D → U ∈ G := by
  obtain ⟨f, h0, hG, hf⟩ := strict_parameter_of_full_tangent G hfull
  exact local_reachable_of_strict_parameter G hunit f h0 hG hf

end RecognitionPhysics.Derivation.Quantum.CubeExactControlBasis
