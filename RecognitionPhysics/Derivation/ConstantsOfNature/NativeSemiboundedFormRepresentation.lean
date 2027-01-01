import RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormLowerBound

noncomputable section
open UniformSpace
open scoped InnerProductSpace
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormRepresentation
open RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion NativeSemiboundedFormOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E) (hd : Dense (d.A.domain : Set E))

def operatorFormVector (u : (represented d hd).domain) : FormCompletion d :=
  (completedInclusion d).adjoint (shifted d hd u)

theorem operatorFormVector_inclusion (u : (represented d hd).domain) :
    completedInclusion d (operatorFormVector d hd u) = (u : E) :=
  shifted_forward d hd u

theorem operatorFormVector_unique (u : (represented d hd).domain)
    (w : FormCompletion d) (hw : completedInclusion d w = (u : E)) :
    w = operatorFormVector d hd u :=
  completedInclusion_injective d (hw.trans (operatorFormVector_inclusion d hd u).symm)

theorem operatorFormVector_original (x : d.A.domain) :
    operatorFormVector d hd ⟨(x : E), original_mem_represented d hd x⟩ =
      ((⟨x⟩ : FormDomain d) : FormCompletion d) := by
  apply completedInclusion_injective d
  rw [operatorFormVector_inclusion, completedInclusion_coe]

theorem operatorFormVector_pairing (u v : (represented d hd).domain) :
    inner ℂ (operatorFormVector d hd u) (operatorFormVector d hd v) =
      inner ℂ (u : E) (shifted d hd v) := by
  calc
    inner ℂ (operatorFormVector d hd u) (operatorFormVector d hd v) =
        inner ℂ (completedInclusion d (operatorFormVector d hd u))
          (shifted d hd v) :=
      ContinuousLinearMap.adjoint_inner_right (completedInclusion d)
        (operatorFormVector d hd u) (shifted d hd v)
    _ = inner ℂ (u : E) (shifted d hd v) := by
      rw [operatorFormVector_inclusion]

def completedEnergyForm (u v : FormCompletion d) : ℂ :=
  inner ℂ u v - ((1 - d.level : ℝ) : ℂ) *
    inner ℂ (completedInclusion d u) (completedInclusion d v)

theorem completedEnergyForm_shifted (u v : FormCompletion d) :
    completedEnergyForm d u v + ((1 - d.level : ℝ) : ℂ) *
        inner ℂ (completedInclusion d u) (completedInclusion d v) =
      inner ℂ u v := by
  exact sub_add_cancel _ _

theorem completedEnergyForm_original (x y : FormDomain d) :
    completedEnergyForm d (x : FormCompletion d) (y : FormCompletion d) =
      inner ℂ (x : E) (d.A y) := by
  unfold completedEnergyForm
  rw [Completion.inner_coe, completedInclusion_coe, completedInclusion_coe]
  change form d x y - ((1 - d.level : ℝ) : ℂ) * inner ℂ (x : E) (y : E) = _
  unfold form
  exact add_sub_cancel_right _ _

theorem completedEnergyForm_operator_test (w : FormCompletion d)
    (v : (represented d hd).domain) :
    completedEnergyForm d w (operatorFormVector d hd v) =
      inner ℂ (completedInclusion d w) (represented d hd v) := by
  unfold completedEnergyForm
  rw [operatorFormVector_inclusion]
  change inner ℂ w ((completedInclusion d).adjoint (shifted d hd v)) -
      ((1 - d.level : ℝ) : ℂ) * inner ℂ (completedInclusion d w) (v : E) = _
  rw [ContinuousLinearMap.adjoint_inner_right, represented_apply,
    inner_sub_right, inner_smul_right]

theorem completedEnergyForm_operator_pairing (u v : (represented d hd).domain) :
    completedEnergyForm d (operatorFormVector d hd u) (operatorFormVector d hd v) =
      inner ℂ (u : E) (represented d hd v) := by
  rw [completedEnergyForm_operator_test, operatorFormVector_inclusion]

theorem represented_energy_form (u : (represented d hd).domain) :
    (inner ℂ (u : E) (represented d hd u)).re =
      ‖operatorFormVector d hd u‖ ^ 2 - (1 - d.level) * ‖(u : E)‖ ^ 2 := by
  have hs : (inner ℂ (u : E) (u : E)).re = ‖(u : E)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (u : E)).symm
  change (inner ℂ (u : E) (represented d hd u)).re =
    ‖(completedInclusion d).adjoint (shifted d hd u)‖ ^ 2 -
      (1 - d.level) * ‖(u : E)‖ ^ 2
  simp only [represented_apply, inner_sub_right, inner_smul_right,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs, shifted_energy_identity]

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormRepresentation
