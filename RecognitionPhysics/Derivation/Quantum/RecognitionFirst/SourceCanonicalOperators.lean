import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzSelfAdjointMomentum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.Defs

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SourceCanonicalOperators

open SchwartzCanonicalOperators
open scoped Topology InnerProductSpace

abbrev SourceH (A : Type*) := lp (fun _ : A => Hilbert) 2
abbrev SourceDomain (A : Type*) := A →₀ Domain

variable {A : Type*}

def sourceInclusion : SourceDomain A →ₗ[ℂ] SourceH A where
  toFun f := ⟨fun a => inclusion (f a), by
    apply (memℓp_zero ?_).of_exponent_ge (zero_le _)
    apply f.finite_support.subset
    intro a ha
    change f a ≠ 0
    intro hz
    exact ha (by simp [hz])⟩
  map_add' f g := by
    apply lp.ext
    funext a
    exact map_add inclusion (f a) (g a)
  map_smul' c f := by
    apply lp.ext
    funext a
    exact map_smul inclusion c (f a)

@[simp] theorem sourceInclusion_apply (f : SourceDomain A) (a : A) :
    sourceInclusion f a = inclusion (f a) := rfl

theorem sourceInclusion_injective :
    Function.Injective (sourceInclusion (A := A)) := by
  intro f g h
  apply Finsupp.ext
  intro a
  apply inclusion_injective
  exact congrArg (fun v : SourceH A => v a) h

@[simp] theorem sourceInclusion_single [DecidableEq A] (a : A) (f : Domain) :
    sourceInclusion (Finsupp.single a f) =
      (lp.single 2 a (inclusion f) : SourceH A) := by
  classical
  apply lp.ext
  funext b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

def sourceRange : Submodule ℂ (SourceH A) := LinearMap.range sourceInclusion

def sourceDomainEquiv : SourceDomain A ≃ₗ[ℂ] sourceRange (A := A) :=
  LinearEquiv.ofInjective sourceInclusion sourceInclusion_injective

@[simp] theorem sourceDomainEquiv_coe (f : SourceDomain A) :
    (sourceDomainEquiv f : SourceH A) = sourceInclusion f := rfl

theorem sourceRange_orthogonal_eq_bot : (sourceRange (A := A))ᗮ = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro y hy
  have hz : y = 0 := by
    apply lp.ext
    funext a
    apply (restriction_dense position.toLinearMap).eq_of_inner_right
    intro v
    obtain ⟨f, rfl⟩ := domainEquiv.surjective v
    have h := Submodule.inner_right_of_mem_orthogonal
      (show sourceInclusion (Finsupp.single a f) ∈ sourceRange (A := A) from ⟨_, rfl⟩) hy
    rw [sourceInclusion_single, lp.inner_single_left] at h
    change inner ℂ (inclusion f) (y a) = inner ℂ (inclusion f) 0
    simpa only [inner_zero_right] using h
  simpa only [Submodule.mem_bot] using hz

theorem sourceRange_dense : Dense (sourceRange (A := A) : Set (SourceH A)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr sourceRange_orthogonal_eq_bot)

def coreOperator (T : Domain →ₗ[ℂ] Domain) :
    SourceDomain A →ₗ[ℂ] SourceDomain A := Finsupp.mapRange.linearMap T

@[simp] theorem coreOperator_apply (T : Domain →ₗ[ℂ] Domain)
    (f : SourceDomain A) (a : A) : coreOperator T f a = T (f a) := rfl

@[simp] theorem coreOperator_single (T : Domain →ₗ[ℂ] Domain) (a : A) (f : Domain) :
    coreOperator T (Finsupp.single a f) = Finsupp.single a (T f) := by
  classical
  ext b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

def sourceRestriction (T : Domain →ₗ[ℂ] Domain) : SourceH A →ₗ.[ℂ] SourceH A where
  domain := sourceRange
  toFun := sourceInclusion.comp ((coreOperator T).comp sourceDomainEquiv.symm.toLinearMap)

@[simp] theorem sourceRestriction_apply (T : Domain →ₗ[ℂ] Domain) (f : SourceDomain A) :
    sourceRestriction T (sourceDomainEquiv f) = sourceInclusion (coreOperator T f) := by
  change sourceInclusion (coreOperator T (sourceDomainEquiv.symm (sourceDomainEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem sourceRestriction_dense (T : Domain →ₗ[ℂ] Domain) :
    Dense ((sourceRestriction (A := A) T).domain : Set (SourceH A)) := sourceRange_dense

def sourceMaximal (T : Domain →ₗ[ℂ] Domain) : SourceH A →ₗ.[ℂ] SourceH A :=
  (sourceRestriction T).adjoint

theorem source_adjoint_pairing (T : Domain →ₗ[ℂ] Domain)
    (y : (sourceMaximal (A := A) T).domain) (a : A) (f : Domain) :
    inner ℂ (sourceMaximal T y a) (inclusion f) =
      inner ℂ ((y : SourceH A) a) (inclusion (T f)) := by
  classical
  have h := LinearPMap.adjoint_isFormalAdjoint (sourceRestriction_dense (A := A) T)
    y (sourceDomainEquiv (Finsupp.single a f))
  simpa only [sourceRestriction_apply, sourceDomainEquiv_coe,
    coreOperator_single, sourceInclusion_single, lp.inner_single_right] using h

theorem source_adjoint_coordinate_mem (T : Domain →ₗ[ℂ] Domain)
    (y : (sourceMaximal (A := A) T).domain) (a : A) :
    (y : SourceH A) a ∈ (restriction T).adjoint.domain := by
  apply LinearPMap.mem_adjoint_domain_of_exists
  refine ⟨sourceMaximal T y a, ?_⟩
  intro v
  obtain ⟨f, rfl⟩ := domainEquiv.surjective v
  simpa only [restriction_apply, domainEquiv_coe] using source_adjoint_pairing T y a f

def sourceCoordinateDomain (T : Domain →ₗ[ℂ] Domain)
    (y : (sourceMaximal (A := A) T).domain) (a : A) : (restriction T).adjoint.domain :=
  ⟨(y : SourceH A) a, source_adjoint_coordinate_mem T y a⟩

theorem source_adjoint_coordinate (T : Domain →ₗ[ℂ] Domain)
    (y : (sourceMaximal (A := A) T).domain) (a : A) :
    sourceMaximal T y a = (restriction T).adjoint (sourceCoordinateDomain T y a) := by
  symm
  apply LinearPMap.adjoint_apply_eq (restriction_dense T)
  intro v
  obtain ⟨f, rfl⟩ := domainEquiv.surjective v
  simpa only [restriction_apply, domainEquiv_coe, sourceCoordinateDomain] using
    source_adjoint_pairing T y a f

theorem sourceRestriction_symmetric (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).IsFormalAdjoint (restriction T)) :
    (sourceRestriction (A := A) T).IsFormalAdjoint (sourceRestriction T) := by
  intro x y
  obtain ⟨f, rfl⟩ := sourceDomainEquiv.surjective x
  obtain ⟨g, rfl⟩ := sourceDomainEquiv.surjective y
  rw [sourceRestriction_apply, sourceRestriction_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  simpa only [sourceInclusion_apply, sourceDomainEquiv_coe, coreOperator_apply,
    restriction_apply, domainEquiv_coe] using hT (domainEquiv (f a)) (domainEquiv (g a))

theorem sourceMaximal_symmetric (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).adjoint.IsFormalAdjoint (restriction T).adjoint) :
    (sourceMaximal (A := A) T).IsFormalAdjoint (sourceMaximal T) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  rw [source_adjoint_coordinate, source_adjoint_coordinate]
  exact hT (sourceCoordinateDomain T x a) (sourceCoordinateDomain T y a)

theorem sourceMaximal_selfAdjoint (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).IsFormalAdjoint (restriction T))
    (hAdj : (restriction T).adjoint.IsFormalAdjoint (restriction T).adjoint) :
    IsSelfAdjoint (sourceMaximal (A := A) T) :=
  adjoint_selfAdjoint_of_symmetric (sourceRestriction T) (sourceRestriction_dense T)
    (sourceRestriction_symmetric T hT) (sourceMaximal_symmetric T hAdj)

theorem sourceMaximal_domain_iff (T : Domain →ₗ[ℂ] Domain) (y : SourceH A) :
    y ∈ (sourceMaximal T).domain ↔
      ∃ g : SourceH A, ∀ a, ∃ ha : y a ∈ (restriction T).adjoint.domain,
        (restriction T).adjoint ⟨y a, ha⟩ = g a := by
  constructor
  · intro hy
    refine ⟨sourceMaximal T ⟨y, hy⟩, fun a => ⟨source_adjoint_coordinate_mem T ⟨y, hy⟩ a, ?_⟩⟩
    exact (source_adjoint_coordinate T ⟨y, hy⟩ a).symm
  · rintro ⟨g, hg⟩
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨g, ?_⟩
    intro v
    obtain ⟨f, rfl⟩ := sourceDomainEquiv.surjective v
    rw [sourceRestriction_apply, sourceDomainEquiv_coe, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro a
    obtain ⟨ha, hga⟩ := hg a
    rw [← hga]
    simpa only [domainEquiv_coe, restriction_apply, sourceInclusion_apply,
      coreOperator_apply] using LinearPMap.adjoint_isFormalAdjoint (restriction_dense T)
        ⟨y a, ha⟩ (domainEquiv (f a))

def sourcePosition : SourceH A →ₗ.[ℂ] SourceH A := sourceMaximal position.toLinearMap
def sourceMomentum (action : ℝ) : SourceH A →ₗ.[ℂ] SourceH A :=
  sourceMaximal (momentum action).toLinearMap

theorem sourcePosition_selfAdjoint : IsSelfAdjoint (sourcePosition (A := A)) :=
  sourceMaximal_selfAdjoint position.toLinearMap
    positionRestriction_symmetric maximalPosition_symmetric

theorem sourceMomentum_selfAdjoint (action : ℝ) (ha : action ≠ 0) :
    IsSelfAdjoint (sourceMomentum (A := A) action) :=
  sourceMaximal_selfAdjoint (momentum action).toLinearMap
    (momentumRestriction_symmetric action) (maximalMomentum_symmetric action ha)

theorem source_core_commutator (action : ℝ) (f : SourceDomain A) :
    sourceInclusion (coreOperator position.toLinearMap
      (coreOperator (momentum action).toLinearMap f)) -
    sourceInclusion (coreOperator (momentum action).toLinearMap
      (coreOperator position.toLinearMap f)) =
      (Complex.I * (action : ℂ)) • sourceInclusion f := by
  apply lp.ext
  funext a
  exact canonical_commutator_L2 action (f a)

theorem sourceRestriction_le_maximal (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).IsFormalAdjoint (restriction T)) :
    sourceRestriction (A := A) T ≤ sourceMaximal T :=
  LinearPMap.IsFormalAdjoint.le_adjoint (sourceRestriction_dense T)
    (sourceRestriction_symmetric T hT)

def sourceMaximalCoreDomain (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).IsFormalAdjoint (restriction T)) (f : SourceDomain A) :
    (sourceMaximal (A := A) T).domain :=
  ⟨sourceInclusion f, (sourceRestriction_le_maximal T hT).1
    (sourceDomainEquiv f).property⟩

@[simp] theorem sourceMaximal_on_core (T : Domain →ₗ[ℂ] Domain)
    (hT : (restriction T).IsFormalAdjoint (restriction T)) (f : SourceDomain A) :
    sourceMaximal T (sourceMaximalCoreDomain T hT f) =
      sourceInclusion (coreOperator T f) := by
  calc
    _ = sourceRestriction T (sourceDomainEquiv f) :=
      ((sourceRestriction_le_maximal T hT).2 rfl).symm
    _ = _ := sourceRestriction_apply T f

def sourcePositionDomain (f : SourceDomain A) : (sourcePosition (A := A)).domain :=
  sourceMaximalCoreDomain position.toLinearMap positionRestriction_symmetric f

def sourceMomentumDomain (action : ℝ) (f : SourceDomain A) :
    (sourceMomentum (A := A) action).domain :=
  sourceMaximalCoreDomain (momentum action).toLinearMap
    (momentumRestriction_symmetric action) f

@[simp] theorem sourcePosition_on_core (f : SourceDomain A) :
    sourcePosition (sourcePositionDomain f) =
      sourceInclusion (coreOperator position.toLinearMap f) :=
  sourceMaximal_on_core position.toLinearMap positionRestriction_symmetric f

@[simp] theorem sourceMomentum_on_core (action : ℝ) (f : SourceDomain A) :
    sourceMomentum action (sourceMomentumDomain action f) =
      sourceInclusion (coreOperator (momentum action).toLinearMap f) :=
  sourceMaximal_on_core (momentum action).toLinearMap
    (momentumRestriction_symmetric action) f

theorem source_maximal_commutator (action : ℝ) (f : SourceDomain A) :
    sourcePosition (sourcePositionDomain (coreOperator (momentum action).toLinearMap f)) -
      sourceMomentum action (sourceMomentumDomain action
        (coreOperator position.toLinearMap f)) =
      (Complex.I * (action : ℂ)) • sourceInclusion f := by
  rw [sourcePosition_on_core, sourceMomentum_on_core]
  exact source_core_commutator action f

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SourceCanonicalOperators
