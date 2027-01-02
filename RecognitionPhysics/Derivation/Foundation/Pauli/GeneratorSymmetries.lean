import RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates

/-!
# What linear maps preserve the fifteen generators?

Each such map acts on the multiplicity space of each block independently.
Within a block, exactly the same linear map acts at each of the sixteen
positions. No inner product, dimension bound or injectivity is needed.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries

open BlockCoordinates NativeRetainedPauliCertificate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : ComplexBlocks →ₐ[ℂ] Module.End ℂ V)
  (σ : ComplexBlocks →ₐ[ℂ] Module.End ℂ W)
  (T : V →ₗ[ℂ] W)

def intertwining : Subalgebra ℂ ComplexBlocks where
  carrier := {M | ∀ x, T (ρ M x) = σ M (T x)}
  add_mem' {M N} hM hN x := by
    simp only [map_add, LinearMap.add_apply, hM x, hN x]
  mul_mem' {M N} hM hN x := by
    simp only [map_mul, Module.End.mul_apply, hM (ρ N x), hN x]
  algebraMap_mem' c x := by
    simp [Algebra.algebraMap_eq_smul_one]

def Preserves : Prop :=
  ∀ g : Fin 15, ∀ x, T (ρ (complexify (generator g)) x) = σ (complexify (generator g)) (T x)

theorem generators_iff :
    Preserves ρ σ T ↔ ∀ M : ComplexBlocks, ∀ x, T (ρ M x) = σ M (T x) := by
  constructor
  · intro h M
    have aux : Algebra.adjoin ℂ (Set.range fun g => complexify (generator g)) ≤
        intertwining ρ σ T := by
      apply Algebra.adjoin_le
      rintro _ ⟨g, rfl⟩
      exact h g
    rw [generator_adjoin_eq_top] at aux
    exact aux (show M ∈ (⊤ : Subalgebra ℂ ComplexBlocks) from trivial)
  · exact fun h g => h (complexify (generator g))

abbrev Maps := ∀ s : Fin 4, Fiber ρ s →ₗ[ℂ] Fiber σ s

def ActsBy (U : Maps ρ σ) : Prop :=
  ∀ x s i, analyze σ (T x) s i = U s (analyze ρ x s i)

theorem fiber_unique {U U' : Maps ρ σ} (h : ActsBy ρ σ T U)
    (h' : ActsBy ρ σ T U') : U = U' := by
  funext s
  ext z
  have e : analyze ρ z s 0 = z := Subtype.ext z.property
  have v := (h z s 0).symm.trans (h' z s 0)
  rw [e] at v
  exact congrArg Subtype.val v

theorem preserves_of_fibers {U : Maps ρ σ} (h : ActsBy ρ σ T U) : Preserves ρ σ T := by
  apply (generators_iff ρ σ T).mpr
  intro M x
  apply (decomposition σ).injective
  change analyze σ _ = analyze σ _
  funext s i
  unfold ActsBy at h
  rw [h, action_in_coordinates, action_in_coordinates]
  simp only [map_sum, map_smul, h]

/-- An exact classification, including vanishing multiplicity spaces. -/
theorem classification :
    Preserves ρ σ T ↔ ∃! U : Maps ρ σ, ActsBy ρ σ T U := by
  constructor
  · intro h
    have a := (generators_iff ρ σ T).mp h
    let U : Maps ρ σ := fun s =>
      { toFun := fun z => ⟨T z, by
          change σ (E s 0 0) (T z) = T z
          rw [← a, show ρ (E s 0 0) (z : V) = z from z.property]⟩
        map_add' := fun x y => Subtype.ext (map_add T (x : V) (y : V))
        map_smul' := fun c x => Subtype.ext (map_smul T c (x : V)) }
    have hu : ActsBy ρ σ T U := fun x s i => Subtype.ext (a (E s 0 i) x).symm
    exact ⟨U, hu, fun _ hv => fiber_unique ρ σ T hv hu⟩
  · rintro ⟨U, h, _⟩
    exact preserves_of_fibers ρ σ T h

/-- Every choice on multiplicity spaces is realized by a unique intertwiner. -/
theorem realize (U : Maps ρ σ) :
    ∃! S : V →ₗ[ℂ] W, Preserves ρ σ S ∧ ActsBy ρ σ S U := by
  let A : Charts ρ →ₗ[ℂ] Charts σ :=
    { toFun := fun z s i => U s (z s i)
      map_add' := fun x y => by
        funext s i
        exact map_add (U s) (x s i) (y s i)
      map_smul' := fun c x => by
        funext s i
        exact map_smul (U s) c (x s i) }
  let S := (decomposition σ).symm.toLinearMap.comp (A.comp (decomposition ρ).toLinearMap)
  have h : ActsBy ρ σ S U := by
    intro x s i
    exact congrFun (congrFun (analyze_synthesize σ (A (analyze ρ x))) s) i
  refine ⟨S, ⟨preserves_of_fibers ρ σ S h, h⟩, ?_⟩
  intro R hR
  ext x
  apply (decomposition σ).injective
  funext s i
  exact (hR.2 x s i).trans (h x s i).symm

end RecognitionPhysics.Derivation.Foundation.Pauli.GeneratorSymmetries
