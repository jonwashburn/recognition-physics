import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
open UniformSpace
open scoped InnerProductSpace
namespace RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  A : E →ₗ.[ℂ] E
  level : ℝ
  formal : A.IsFormalAdjoint A
  lower : ∀ x : A.domain, level * ‖(x : E)‖ ^ 2 ≤ (inner ℂ (x : E) (A x)).re

structure FormDomain (d : Data E) where
  strong : d.A.domain

def domainEquiv (d : Data E) : FormDomain d ≃ d.A.domain where
  toFun := fun x => x.strong
  invFun := fun x => ⟨x⟩
  left_inv x := by cases x; rfl
  right_inv x := rfl

instance (d : Data E) : AddCommGroup (FormDomain d) := (domainEquiv d).addCommGroup
instance (d : Data E) : Module ℂ (FormDomain d) := Equiv.module ℂ (domainEquiv d)
instance (d : Data E) : Coe (FormDomain d) d.A.domain where
  coe x := x.strong
instance (d : Data E) : CoeOut (FormDomain d) E where
  coe x := x.strong.val

@[simp] theorem coe_add (d : Data E) (x y : FormDomain d) :
    ((x + y : FormDomain d) : E) = (x : E) + (y : E) := rfl
@[simp] theorem coe_smul (d : Data E) (r : ℂ) (x : FormDomain d) :
    ((r • x : FormDomain d) : E) = r • (x : E) := rfl

def form (d : Data E) (x y : FormDomain d) : ℂ :=
  inner ℂ (x : E) (d.A y) + ((1 - d.level : ℝ) : ℂ) * inner ℂ (x : E) (y : E)

theorem form_coercive (d : Data E) (x : FormDomain d) :
    ‖(x : E)‖ ^ 2 ≤ (form d x x).re := by
  have h := d.lower x.strong
  have hs : (inner ℂ (x : E) (x : E)).re = ‖(x : E)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (x : E)).symm
  simp only [form, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hs]
  nlinarith

def core (d : Data E) : InnerProductSpace.Core ℂ (FormDomain d) where
  inner := form d
  conj_inner_symm x y := by
    simp only [form, map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
    rw [d.formal x.strong y.strong]
  re_inner_nonneg x := (sq_nonneg ‖(x : E)‖).trans (form_coercive d x)
  add_left x y z := by
    simp only [form, coe_add, inner_add_left, mul_add]
    ring
  smul_left x y r := by
    simp only [form, coe_smul, inner_smul_left]
    ring
  definite x hx := by
    have h := form_coercive d x
    rw [hx, Complex.zero_re] at h
    have hn : ‖(x : E)‖ = 0 := by nlinarith [norm_nonneg (x : E)]
    apply (domainEquiv d).injective
    exact Subtype.ext (norm_eq_zero.mp hn)

instance formNorm (d : Data E) : NormedAddCommGroup (FormDomain d) :=
  (core d).toNormedAddCommGroup
instance formInner (d : Data E) : InnerProductSpace ℂ (FormDomain d) :=
  InnerProductSpace.ofCore (core d).toCore

theorem original_norm_le (d : Data E) (x : FormDomain d) : ‖(x : E)‖ ≤ ‖x‖ := by
  have h := form_coercive d x
  have hs : (form d x x).re = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [hs] at h
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [pow_two] using h)

def inclusion (d : Data E) : FormDomain d →L[ℂ] E :=
  (show FormDomain d →ₗ[ℂ] E from {
    toFun := fun x => (x : E)
    map_add' := fun x y => coe_add d x y
    map_smul' := fun r x => coe_smul d r x }).mkContinuous 1 (by
      intro x
      simpa only [one_mul] using original_norm_le d x)

abbrev FormCompletion (d : Data E) := Completion (FormDomain d)

variable [CompleteSpace E]

def completedInclusion (d : Data E) : FormCompletion d →L[ℂ] E :=
  (inclusion d).extend (Completion.toComplL (𝕜 := ℂ) (E := FormDomain d) :
      FormDomain d →L[ℂ] FormCompletion d)

theorem completedInclusion_coe (d : Data E) (x : FormDomain d) :
    completedInclusion d (x : FormCompletion d) = (x : E) := by
  exact ContinuousLinearMap.extend_eq (inclusion d)
    (e := (Completion.toComplL (𝕜 := ℂ) (E := FormDomain d) :
      FormDomain d →L[ℂ] FormCompletion d))
    Completion.denseRange_coe (Completion.isUniformInducing_coe (FormDomain d)) x

theorem completed_pairing (d : Data E) (y : FormDomain d) (u : FormCompletion d) :
    inner ℂ (y : FormCompletion d) u =
      inner ℂ (d.A y + ((1 - d.level : ℝ) : ℂ) • (y : E)) (completedInclusion d u) := by
  have hl : Continuous (fun v : FormCompletion d => inner ℂ (y : FormCompletion d) v) :=
    (Completion.continuous_inner (𝕜 := ℂ) (E := FormDomain d)).comp
      (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun v : FormCompletion d =>
      inner ℂ (d.A y + ((1 - d.level : ℝ) : ℂ) • (y : E)) (completedInclusion d v)) :=
    continuous_const.inner (completedInclusion d).continuous
  refine Completion.induction_on u (isClosed_eq hl hr) ?_
  intro x
  rw [Completion.inner_coe, completedInclusion_coe]
  change form d y x = _
  rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, d.formal y.strong x.strong]
  rfl

theorem completedInclusion_kernel_zero (d : Data E) (u : FormCompletion d)
    (hu : completedInclusion d u = 0) : u = 0 := by
  have htest (y : FormDomain d) : inner ℂ (y : FormCompletion d) u = 0 := by
    rw [completed_pairing, hu, inner_zero_right]
  have hall (w : FormCompletion d) : inner ℂ w u = 0 := by
    have hl : Continuous (fun v : FormCompletion d => inner ℂ v u) :=
      (Completion.continuous_inner (𝕜 := ℂ) (E := FormDomain d)).comp
        (continuous_id.prodMk continuous_const)
    refine Completion.induction_on w (isClosed_eq hl continuous_const) htest
  exact inner_self_eq_zero.mp (hall u)

theorem completedInclusion_injective (d : Data E) : Function.Injective (completedInclusion d) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply completedInclusion_kernel_zero d
  rw [map_sub, huv, sub_self]

theorem completedInclusion_denseRange (d : Data E)
    (hd : Dense (d.A.domain : Set E)) : DenseRange (completedInclusion d) := by
  apply hd.mono
  intro x hx
  exact ⟨((⟨⟨x,hx⟩⟩ : FormDomain d) : FormCompletion d), completedInclusion_coe d _⟩

end RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion
