import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSelfAdjointCriterion

open LinearPMap
open scoped InnerProductSpace

noncomputable section

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem real_shift_inner
    {T S : E →ₗ.[ℂ] E} (h : T.IsFormalAdjoint S)
    (r : ℝ) (x : T.domain) (y : S.domain) :
    inner ℂ (T x + (r : ℂ) • (x : E)) (y : E) =
      inner ℂ (x : E) (S y + (r : ℂ) • (y : E)) := by
  rw [inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, h x y]

theorem formalAdjoint_le_of_surjective_real_shift
    (A S : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A)
    (hSA : S.IsFormalAdjoint A)
    (r : ℝ)
    (hSurj : Function.Surjective
      (fun u : A.domain => A u + (r : ℂ) • (u : E))) :
    S ≤ A := by
  have hw : ∀ y : S.domain,
      ∃ u : A.domain, (y : E) = (u : E) ∧ S y = A u := by
    intro y
    obtain ⟨u, hu⟩ := hSurj (S y + (r : ℂ) • (y : E))
    have hy : (y : E) = (u : E) := by
      apply ext_inner_right ℂ
      intro w
      obtain ⟨v, hv⟩ := hSurj w
      rw [← hv]
      calc
        inner ℂ (y : E) (A v + (r : ℂ) • (v : E)) =
            inner ℂ (S y + (r : ℂ) • (y : E)) (v : E) :=
          (real_shift_inner hSA r y v).symm
        _ = inner ℂ (A u + (r : ℂ) • (u : E)) (v : E) :=
          congrArg (fun t : E => inner ℂ t (v : E)) hu.symm
        _ = inner ℂ (u : E) (A v + (r : ℂ) • (v : E)) :=
          real_shift_inner hA r u v
    refine ⟨u, hy, ?_⟩
    change A u + (r : ℂ) • (u : E) = S y + (r : ℂ) • (y : E) at hu
    rw [← hy] at hu
    exact (add_right_cancel hu).symm
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, _⟩ := hw ⟨y, hy⟩
    change y = (u : E) at hu
    rw [hu]
    exact u.property
  · intro y u hyu
    obtain ⟨v, hyv, hSv⟩ := hw y
    have hvu : v = u := Subtype.ext (hyv.symm.trans hyu)
    exact hSv.trans (congrArg (fun t : A.domain => A t) hvu)

theorem isSelfAdjoint_of_surjective_real_shift
    (A : E →ₗ.[ℂ] E)
    (hDense : Dense (A.domain : Set E))
    (hSymmetric : A.IsFormalAdjoint A)
    (r : ℝ)
    (hSurj : Function.Surjective
      (fun u : A.domain => A u + (r : ℂ) • (u : E))) :
    IsSelfAdjoint A := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · exact formalAdjoint_le_of_surjective_real_shift
      A A† hSymmetric
      (LinearPMap.adjoint_isFormalAdjoint hDense) r hSurj
  · exact hSymmetric.le_adjoint hDense

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSelfAdjointCriterion
