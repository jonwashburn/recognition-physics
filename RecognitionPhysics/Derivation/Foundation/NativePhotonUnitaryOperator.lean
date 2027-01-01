import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryOperator

open LinearPMap
open scoped InnerProductSpace

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def transportedDomain (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) :
    Submodule ℂ F :=
  A.domain.comap e.symm.toLinearEquiv.toLinearMap

def pullDomain (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) :
    transportedDomain e A →ₗ[ℂ] A.domain :=
  (e.symm.toLinearEquiv.toLinearMap.comp
    (transportedDomain e A).subtype).codRestrict A.domain
      (fun y => y.property)

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pullDomain_coe
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : transportedDomain e A) :
    (pullDomain e A y : E) = e.symm (y : F) := rfl

def conjugate (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) :
    F →ₗ.[ℂ] F :=
  ⟨transportedDomain e A,
    e.toLinearEquiv.toLinearMap.comp
      (A.toFun.comp (pullDomain e A))⟩

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem conjugate_mem_domain
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (y : F) :
    y ∈ (conjugate e A).domain ↔ e.symm y ∈ A.domain := Iff.rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_apply
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) :
    conjugate e A y = e (A (pullDomain e A y)) := rfl

def pushDomain (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (x : A.domain) : (conjugate e A).domain :=
  ⟨e (x : E), by
    change e.symm (e (x : E)) ∈ A.domain
    simpa only [e.symm_apply_apply] using x.property⟩

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pushDomain_coe
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (x : A.domain) :
    (pushDomain e A x : F) = e (x : E) := rfl

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pullDomain_pushDomain
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (x : A.domain) :
    pullDomain e A (pushDomain e A x) = x :=
  Subtype.ext (e.symm_apply_apply (x : E))

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem pushDomain_pullDomain
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) :
    pushDomain e A (pullDomain e A y) = y :=
  Subtype.ext (e.apply_symm_apply (y : F))

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_pushDomain
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (x : A.domain) :
    conjugate e A (pushDomain e A x) = e (A x) := by
  rw [conjugate_apply, pullDomain_pushDomain]

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_domain_eq_image
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) :
    ((conjugate e A).domain : Set F) = e '' (A.domain : Set E) := by
  ext y
  constructor
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ A.domain
    simpa only [e.symm_apply_apply] using hx

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_denseDomain
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hDense : Dense (A.domain : Set E)) :
    Dense ((conjugate e A).domain : Set F) := by
  rw [conjugate_domain_eq_image]
  exact e.surjective.denseRange.dense_image e.continuous hDense

omit [CompleteSpace E] [CompleteSpace F] in

theorem inner_map_right
    (e : E ≃ₗᵢ[ℂ] F) (y : F) (x : E) :
    inner ℂ y (e x) = inner ℂ (e.symm y) x := by
  simpa only [e.symm_apply_apply] using
    (e.symm.inner_map_map y (e x)).symm

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_isFormalAdjoint
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) :
    (conjugate e A).IsFormalAdjoint (conjugate e A) := by
  intro u v
  change inner ℂ (e (A (pullDomain e A u))) (v : F) =
    inner ℂ (u : F) (e (A (pullDomain e A v)))
  calc
    inner ℂ (e (A (pullDomain e A u))) (v : F) =
        inner ℂ (A (pullDomain e A u)) (e.symm (v : F)) := by
      simpa only [e.apply_symm_apply] using
        e.inner_map_map (A (pullDomain e A u)) (e.symm (v : F))
    _ = inner ℂ (e.symm (u : F)) (A (pullDomain e A v)) :=
      hA (pullDomain e A u) (pullDomain e A v)
    _ = inner ℂ (u : F) (e (A (pullDomain e A v))) :=
      (inner_map_right e _ _).symm

theorem conjugate_adjoint_mem_and_apply
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A)
    (u : (conjugate e A)†.domain) :
    ∃ hu : (u : F) ∈ (conjugate e A).domain,
      (conjugate e A)† u =
        conjugate e A ⟨(u : F), hu⟩ := by
  have hd := conjugate_denseDomain e A hA.dense_domain
  have hp (x : A.domain) :
      inner ℂ (e.symm ((conjugate e A)† u)) (x : E) =
        inner ℂ (e.symm (u : F)) (A x) := by
    have ht := LinearPMap.adjoint_isFormalAdjoint hd u
      (pushDomain e A x)
    change inner ℂ ((conjugate e A)† u) (e (x : E)) =
      inner ℂ (u : F) (conjugate e A (pushDomain e A x)) at ht
    simpa only [conjugate_pushDomain, inner_map_right] using ht
  have hm : e.symm (u : F) ∈ A†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists (e.symm (u : F))
      ⟨e.symm ((conjugate e A)† u), hp⟩
  have he := LinearPMap.adjoint_apply_eq hA.dense_domain
    ⟨e.symm (u : F), hm⟩ hp
  have ha : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hi : e.symm (u : F) ∈ A.domain := by
    simpa only [ha] using hm
  have hmap :
      A† ⟨e.symm (u : F), hm⟩ =
        A ⟨e.symm (u : F), hi⟩ :=
    (le_of_eq ha : A† ≤ A).2 rfl
  have hvalue :
      A ⟨e.symm (u : F), hi⟩ =
        e.symm ((conjugate e A)† u) :=
    hmap.symm.trans he
  refine ⟨hi, ?_⟩
  calc
    (conjugate e A)† u =
        e (e.symm ((conjugate e A)† u)) :=
      (e.apply_symm_apply _).symm
    _ = e (A ⟨e.symm (u : F), hi⟩) :=
      congrArg e hvalue.symm
    _ = conjugate e A ⟨(u : F), hi⟩ := rfl

theorem conjugate_isSelfAdjoint
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (conjugate e A) := by
  have hd := conjugate_denseDomain e A hA.dense_domain
  have hformal : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using h
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨hm, _⟩ :=
        conjugate_adjoint_mem_and_apply e A hA ⟨y, hy⟩
      exact hm
    · intro u v huv
      obtain ⟨hm, he⟩ := conjugate_adjoint_mem_and_apply e A hA u
      have hv :
          (⟨(u : F), hm⟩ : (conjugate e A).domain) = v :=
        Subtype.ext huv
      rw [hv] at he
      exact he
  · exact (conjugate_isFormalAdjoint e A hformal).le_adjoint hd

theorem conjugate_isClosed
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) :
    (conjugate e A).IsClosed :=
  (conjugate_isSelfAdjoint e A hA).isClosed

omit [CompleteSpace E] [CompleteSpace F] in

theorem conjugate_expectation
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) :
    inner ℂ (y : F) (conjugate e A y) =
      inner ℂ (pullDomain e A y : E) (A (pullDomain e A y)) := by
  change inner ℂ (y : F) (e (A (pullDomain e A y))) =
    inner ℂ (e.symm (y : F)) (A (pullDomain e A y))
  exact inner_map_right e _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_pushDomain_expectation
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (x : A.domain) :
    inner ℂ (pushDomain e A x : F)
        (conjugate e A (pushDomain e A x)) =
      inner ℂ (x : E) (A x) := by
  rw [conjugate_expectation, pullDomain_pushDomain]

omit [CompleteSpace E] [CompleteSpace F] in
theorem pullDomain_norm
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) :
    ‖(pullDomain e A y : E)‖ = ‖(y : F)‖ :=
  e.symm.norm_map (y : F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem pushDomain_norm
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (x : A.domain) :
    ‖(pushDomain e A x : F)‖ = ‖(x : E)‖ :=
  e.norm_map (x : E)

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_lower_bound
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (c : ℝ)
    (hLower : ∀ x : A.domain,
      c * ‖(x : E)‖ ^ 2 ≤ (inner ℂ (x : E) (A x)).re)
    (y : (conjugate e A).domain) :
    c * ‖(y : F)‖ ^ 2 ≤
      (inner ℂ (y : F) (conjugate e A y)).re := by
  rw [conjugate_expectation]
  have h := hLower (pullDomain e A y)
  rw [pullDomain_norm] at h
  exact h

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_nonneg
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (hNonneg : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (y : (conjugate e A).domain) :
    0 ≤ (inner ℂ (y : F) (conjugate e A y)).re := by
  rw [conjugate_expectation]
  exact hNonneg (pullDomain e A y)

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_eigen_iff
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) (μ : ℂ) :
    conjugate e A y = μ • (y : F) ↔
      A (pullDomain e A y) = μ • (pullDomain e A y : E) := by
  constructor
  · intro h
    have hs := congrArg e.symm h
    rw [conjugate_apply, e.symm_apply_apply, _root_.map_smul] at hs
    exact hs
  · intro h
    have hs := congrArg e h
    change e (A (pullDomain e A y)) =
      e (μ • e.symm (y : F)) at hs
    rw [_root_.map_smul, e.apply_symm_apply] at hs
    exact hs

omit [CompleteSpace E] [CompleteSpace F] in
theorem conjugate_kernel_iff
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E)
    (y : (conjugate e A).domain) :
    conjugate e A y = 0 ↔ A (pullDomain e A y) = 0 := by
  simpa only [zero_smul] using
    conjugate_eigen_iff e A y (0 : ℂ)

omit [CompleteSpace E] [CompleteSpace F] in
theorem exists_normalized_eigenvector_iff
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (μ : ℂ) :
    (∃ y : (conjugate e A).domain,
      ‖(y : F)‖ = 1 ∧ conjugate e A y = μ • (y : F)) ↔
    (∃ x : A.domain,
      ‖(x : E)‖ = 1 ∧ A x = μ • (x : E)) := by
  constructor
  · rintro ⟨y, hn, he⟩
    exact ⟨pullDomain e A y,
      (pullDomain_norm e A y).trans hn,
      (conjugate_eigen_iff e A y μ).mp he⟩
  · rintro ⟨x, hn, he⟩
    refine ⟨pushDomain e A x,
      (pushDomain_norm e A x).trans hn, ?_⟩
    simpa only [conjugate_pushDomain, pushDomain_coe, _root_.map_smul] using
      congrArg e he

omit [CompleteSpace E] [CompleteSpace F] in

theorem conjugate_kernel_line
    (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) (v : E)
    (hKernel : ∀ x : A.domain,
      A x = 0 ↔ ∃ c : ℂ, (x : E) = c • v)
    (y : (conjugate e A).domain) :
    conjugate e A y = 0 ↔
      ∃ c : ℂ, (y : F) = c • e v := by
  rw [conjugate_kernel_iff, hKernel]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := congrArg e hc
    simpa only [pullDomain_coe, e.apply_symm_apply, _root_.map_smul] using h
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := congrArg e.symm hc
    simpa only [pullDomain_coe, _root_.map_smul, e.symm_apply_apply] using h

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryOperator
