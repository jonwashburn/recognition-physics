import RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion
import RecognitionPhysics.Derivation.Foundation.NativePhotonSelfAdjointCriterion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section
open UniformSpace
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormOperator
open RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion
open Foundation.NativePhotonSelfAdjointCriterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E) (hd : Dense (d.A.domain : Set E))

def resolvent : E →L[ℂ] E :=
  (completedInclusion d).comp (completedInclusion d).adjoint

include hd in
theorem adjoint_injective : Function.Injective (completedInclusion d).adjoint := by
  have hz : ∀ z, (completedInclusion d).adjoint z = 0 → z = 0 := by
    intro z h
    have hall (x : E) : inner ℂ x z = 0 := by
      refine (completedInclusion_denseRange d hd).induction_on x
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
      intro u
      rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp (hall z)
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, hxy, sub_self]

include hd in
theorem resolvent_injective : Function.Injective (resolvent d) :=
  (completedInclusion_injective d).comp (adjoint_injective d hd)

theorem resolvent_symmetric : (resolvent d).IsSymmetric := by
  intro x y
  change inner ℂ (completedInclusion d ((completedInclusion d).adjoint x)) y =
    inner ℂ x (completedInclusion d ((completedInclusion d).adjoint y))
  calc
    inner ℂ (completedInclusion d ((completedInclusion d).adjoint x)) y =
        inner ℂ ((completedInclusion d).adjoint x)
          ((completedInclusion d).adjoint y) :=
      (ContinuousLinearMap.adjoint_inner_right (completedInclusion d)
        ((completedInclusion d).adjoint x) y).symm
    _ = inner ℂ x (completedInclusion d ((completedInclusion d).adjoint y)) :=
      ContinuousLinearMap.adjoint_inner_left (completedInclusion d)
        ((completedInclusion d).adjoint y) x

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent d) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (resolvent_symmetric d)

include hd in
theorem resolvent_dense : DenseRange (resolvent d) := by
  change Dense (LinearMap.range (resolvent d) : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  exact (ContinuousLinearMap.IsStarNormal.orthogonal_range
    (resolvent_selfAdjoint d).isStarNormal).trans
    (LinearMap.ker_eq_bot_of_injective (resolvent_injective d hd))

def rangeEquiv : E ≃ₗ[ℂ] LinearMap.range (resolvent d).toLinearMap :=
  LinearEquiv.ofInjective (resolvent d).toLinearMap (resolvent_injective d hd)

def shifted : E →ₗ.[ℂ] E where
  domain := LinearMap.range (resolvent d).toLinearMap
  toFun := (rangeEquiv d hd).symm.toLinearMap

theorem shifted_forward (u : (shifted d hd).domain) :
    resolvent d (shifted d hd u) = (u : E) :=
  congrArg Subtype.val ((rangeEquiv d hd).apply_symm_apply u)

theorem shifted_surjective : Function.Surjective (shifted d hd) := by
  intro x
  exact ⟨rangeEquiv d hd x, (rangeEquiv d hd).symm_apply_apply x⟩

theorem shifted_formal : (shifted d hd).IsFormalAdjoint (shifted d hd) := by
  intro u v
  calc
    inner ℂ (shifted d hd u) (v : E) =
        inner ℂ (shifted d hd u) (resolvent d (shifted d hd v)) := by rw [shifted_forward]
    _ = inner ℂ (resolvent d (shifted d hd u)) (shifted d hd v) :=
      (resolvent_symmetric d _ _).symm
    _ = inner ℂ (u : E) (shifted d hd v) := by rw [shifted_forward]

theorem shifted_selfAdjoint : IsSelfAdjoint (shifted d hd) := by
  have hDense : Dense ((shifted d hd).domain : Set E) := by
    change DenseRange (resolvent d)
    exact resolvent_dense d hd
  apply isSelfAdjoint_of_surjective_real_shift (shifted d hd) hDense
    (shifted_formal d hd) 0
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using shifted_surjective d hd

def represented : E →ₗ.[ℂ] E where
  domain := (shifted d hd).domain
  toFun := (shifted d hd).toFun -
    ((1 - d.level : ℝ) : ℂ) • (shifted d hd).domain.subtype

theorem represented_apply (u : (represented d hd).domain) :
    represented d hd u = shifted d hd u - ((1 - d.level : ℝ) : ℂ) • (u : E) := rfl

theorem represented_formal : (represented d hd).IsFormalAdjoint (represented d hd) := by
  intro u v
  rw [represented_apply, represented_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, shifted_formal d hd u v]

theorem represented_selfAdjoint : IsSelfAdjoint (represented d hd) := by
  have hDense : Dense ((represented d hd).domain : Set E) := by
    change DenseRange (resolvent d)
    exact resolvent_dense d hd
  apply isSelfAdjoint_of_surjective_real_shift (represented d hd) hDense
    (represented_formal d hd) (1 - d.level)
  intro x
  obtain ⟨u,hu⟩ := shifted_surjective d hd x
  refine ⟨u, ?_⟩
  change represented d hd u + ((1 - d.level : ℝ) : ℂ) • (u : E) = x
  rw [represented_apply, sub_add_cancel, hu]

theorem adjoint_original_shift (x : FormDomain d) :
    (completedInclusion d).adjoint
      (d.A x + ((1 - d.level : ℝ) : ℂ) • (x : E)) =
        (x : FormCompletion d) := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (completed_pairing d x u).symm

theorem resolvent_original_shift (x : d.A.domain) :
    resolvent d (d.A x + ((1 - d.level : ℝ) : ℂ) • (x : E)) = (x : E) := by
  change completedInclusion d ((completedInclusion d).adjoint _) = _
  rw [adjoint_original_shift d (⟨x⟩ : FormDomain d), completedInclusion_coe]

theorem original_mem_represented (x : d.A.domain) : (x : E) ∈ (represented d hd).domain :=
  ⟨d.A x + ((1 - d.level : ℝ) : ℂ) • (x : E), resolvent_original_shift d x⟩

theorem represented_original_action (x : d.A.domain) :
    represented d hd ⟨(x : E), original_mem_represented d hd x⟩ = d.A x := by
  have he : shifted d hd ⟨(x : E), original_mem_represented d hd x⟩ =
      d.A x + ((1 - d.level : ℝ) : ℂ) • (x : E) := by
    apply resolvent_injective d hd
    rw [shifted_forward, resolvent_original_shift]
  rw [represented_apply, he, add_sub_cancel_right]

theorem original_le_represented : d.A ≤ represented d hd := by
  refine ⟨fun x hx => original_mem_represented d hd ⟨x,hx⟩, ?_⟩
  intro x y hxy
  have hy : y = ⟨(x : E), original_mem_represented d hd x⟩ := Subtype.ext hxy.symm
  rw [hy, represented_original_action]

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormOperator
