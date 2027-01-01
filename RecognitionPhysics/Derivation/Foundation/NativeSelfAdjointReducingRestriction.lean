import RecognitionPhysics.Foundation.NativeSelfAdjointResolvent

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointReducingRestriction
open LinearPMap
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : E →ₗ.[ℂ] E) (K : Submodule ℂ E) [CompleteSpace K]
variable (hK : ∀ x : A.domain, (x : E) ∈ K → A x ∈ K)

def restriction : K →ₗ.[ℂ] K where
  domain := A.domain.comap K.subtype
  toFun :=
    { toFun := fun x => ⟨A ⟨((x : K) : E), x.property⟩,
        hK ⟨((x : K) : E), x.property⟩ (x : K).property⟩
      map_add' := fun x y => Subtype.ext (A.map_add
        ⟨((x : K) : E), x.property⟩ ⟨((y : K) : E), y.property⟩)
      map_smul' := fun c x => Subtype.ext (A.map_smul c
        ⟨((x : K) : E), x.property⟩) }

theorem mem_domain (x : K) :
    x ∈ (restriction A K hK).domain ↔ (x : E) ∈ A.domain := Iff.rfl

theorem restriction_apply (x : (restriction A K hK).domain) :
    ((restriction A K hK x : K) : E) = A ⟨((x : K) : E), x.property⟩ := rfl

theorem dense_domain (hA : IsSelfAdjoint A)
    (hP : ∀ x : A.domain, K.starProjection (x : E) ∈ A.domain) :
    Dense ((restriction A K hK).domain : Set K) := by
  have hSurj : Function.Surjective K.orthogonalProjection := by
    intro x
    exact ⟨(x : E), Submodule.orthogonalProjection_mem_subspace_eq_self x⟩
  apply hSurj.denseRange.dense_of_mapsTo K.orthogonalProjection.continuous hA.dense_domain
  intro x hx
  exact hP ⟨x, hx⟩

theorem isSelfAdjoint (hA : IsSelfAdjoint A)
    (hP : ∀ x : A.domain, K.starProjection (x : E) ∈ A.domain)
    (hC : ∀ x : A.domain,
      A ⟨K.starProjection (x : E), hP x⟩ = K.starProjection (A x)) :
    IsSelfAdjoint (restriction A K hK) := by
  let B := restriction A K hK
  have hd : Dense (B.domain : Set K) := dense_domain A K hK hA hP
  have hs : B.IsFormalAdjoint B := by
    intro x y
    exact RecognitionPhysics.Foundation.NativeSelfAdjointResolvent.symmetric A hA
      ⟨((x : K) : E), x.property⟩ ⟨((y : K) : E), y.property⟩
  have hw : ∀ y : B†.domain, ∃ hy : (y : K) ∈ B.domain,
      B ⟨(y : K), hy⟩ = B† y := by
    intro y
    have hp : ∀ x : A.domain,
        inner ℂ ((B† y : K) : E) (x : E) = inner ℂ ((y : K) : E) (A x) := by
      intro x
      let px : B.domain := ⟨K.orthogonalProjection (x : E), hP x⟩
      have hx : B px = K.orthogonalProjection (A x) := by
        apply Subtype.ext
        exact hC x
      have h := LinearPMap.adjoint_isFormalAdjoint hd y px
      change inner ℂ (B† y) (K.orthogonalProjection (x : E)) =
        inner ℂ (y : K) (B px) at h
      rw [hx] at h
      simpa only [Submodule.inner_orthogonalProjection_eq_of_mem_left] using h
    obtain ⟨hy, hval⟩ := RecognitionPhysics.Foundation.NativeSelfAdjointResolvent.value_of_pairing A hA
      ((y : K) : E) ((B† y : K) : E) hp
    exact ⟨hy, Subtype.ext hval⟩
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro y hy
      exact (hw ⟨y, hy⟩).choose
    · intro y x hyx
      obtain ⟨hy, hh⟩ := hw y
      have hx : (⟨(y : K), hy⟩ : B.domain) = x := Subtype.ext hyx
      exact hh.symm.trans (congrArg (fun z : B.domain => B z) hx)
  · exact hs.le_adjoint hd

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointReducingRestriction
