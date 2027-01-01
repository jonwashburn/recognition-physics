import RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormOperator

noncomputable section
open UniformSpace
open scoped InnerProductSpace
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormOperator
open RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E)

theorem completedInclusion_norm_le (v : FormCompletion d) :
    ‖completedInclusion d v‖ ≤ ‖v‖ := by
  refine Completion.induction_on v
    (isClosed_le (completedInclusion d).continuous.norm continuous_norm) ?_
  intro x
  rw [completedInclusion_coe, Completion.norm_coe]
  exact original_norm_le d x

variable (hd : Dense (d.A.domain : Set E))

theorem shifted_energy_identity (u : (shifted d hd).domain) :
    (inner ℂ (u : E) (shifted d hd u)).re =
      ‖(completedInclusion d).adjoint (shifted d hd u)‖ ^ 2 := by
  have hf : completedInclusion d
      ((completedInclusion d).adjoint (shifted d hd u)) = (u : E) :=
    shifted_forward d hd u
  calc
    (inner ℂ (u : E) (shifted d hd u)).re =
        (inner ℂ (completedInclusion d
          ((completedInclusion d).adjoint (shifted d hd u)))
          (shifted d hd u)).re := by rw [hf]
    _ = (inner ℂ ((completedInclusion d).adjoint (shifted d hd u))
          ((completedInclusion d).adjoint (shifted d hd u))).re := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
    _ = ‖(completedInclusion d).adjoint (shifted d hd u)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem shifted_energy_lower (u : (shifted d hd).domain) :
    ‖(u : E)‖ ^ 2 ≤ (inner ℂ (u : E) (shifted d hd u)).re := by
  have hf : completedInclusion d
      ((completedInclusion d).adjoint (shifted d hd u)) = (u : E) :=
    shifted_forward d hd u
  have hn := completedInclusion_norm_le d
    ((completedInclusion d).adjoint (shifted d hd u))
  rw [hf] at hn
  rw [shifted_energy_identity]
  nlinarith [norm_nonneg (u : E),
    norm_nonneg ((completedInclusion d).adjoint (shifted d hd u))]

theorem represented_lower (u : (represented d hd).domain) :
    d.level * ‖(u : E)‖ ^ 2 ≤ (inner ℂ (u : E) (represented d hd u)).re := by
  have h := shifted_energy_lower d hd u
  have hs : (inner ℂ (u : E) (u : E)).re = ‖(u : E)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (u : E)).symm
  simp only [represented_apply, inner_sub_right, inner_smul_right,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs]
  nlinarith

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormOperator
