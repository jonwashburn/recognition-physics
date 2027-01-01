import RecognitionPhysics.Derivation.ConstantsOfNature.NativeSpatialInjectedResolvent

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSpatialGreenImaginary

open LinearPMap Foundation RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
open NativeAtomicInjectedResolvent
open scoped InnerProductSpace ENNReal

section FullHilbert
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem resolvent_imaginary_pairing (A : F →ₗ.[ℂ] F) (hA : IsSelfAdjoint A)
    (ρ : ℝ) (hρ : ρ ≠ 0) (f : F) :
    (inner ℂ f (resolvent A hA ρ hρ f)).im =
      -ρ * ‖resolvent A hA ρ hρ f‖ ^ 2 := by
  let u := inverseDomain A hA ρ hρ f
  have hs : A u + (Complex.I * (ρ : ℂ)) • (u : F) = f :=
    shift_resolvent A hA ρ hρ f
  change (inner ℂ f (u : F)).im = -ρ * ‖(u : F)‖ ^ 2
  calc
    _ = (inner ℂ (A u + (Complex.I * (ρ : ℂ)) • (u : F)) (u : F)).im :=
      congrArg (fun z : F => (inner ℂ z (u : F)).im) hs.symm
    _ = _ := by
      rw [inner_add_left, inner_smul_left, Complex.add_im,
        expectation_im_zero A hA u]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_im, Complex.mul_re] <;> ring

end FullHilbert

section Spatial
variable {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Whole (ι := ι) (E := E) →ₗ.[ℂ] Whole (ι := ι) (E := E))
    (hA : IsSelfAdjoint A) (ρ : ℝ) (hρ : ρ ≠ 0) (r : ι)

theorem siteGreen_imaginary (v : E) :
    (inner ℂ v (siteGreen A hA ρ hρ r v)).im =
      -ρ * ‖response A hA ρ hρ r v‖ ^ 2 := by
  have hi := resolvent_imaginary_pairing A hA ρ hρ (lp.single 2 r v)
  rw [lp.inner_single_left] at hi
  exact hi

theorem response_norm_split (v : E) :
    ‖response A hA ρ hρ r v‖ ^ 2 =
      ‖siteGreen A hA ρ hρ r v‖ ^ 2 +
        ‖spatialTail A hA ρ hρ r v‖ ^ 2 := by
  have ho : inner ℂ (lp.single 2 r (siteGreen A hA ρ hρ r v))
      (spatialTail A hA ρ hρ r v) = 0 := by
    rw [lp.inner_single_left, spatialTail_at_injection, inner_zero_right]
  calc
    _ = ‖lp.single (E := fun _ : ι => E) 2 r (siteGreen A hA ρ hρ r v) +
        spatialTail A hA ρ hρ r v‖ ^ 2 :=
      congrArg (fun x : Whole (ι := ι) (E := E) => ‖x‖ ^ 2) (response_split A hA ρ hρ r v)
    _ = _ := by
      rw [norm_add_sq (𝕜 := ℂ), ho,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp

theorem siteGreen_imaginary_with_tail (v : E) :
    (inner ℂ v (siteGreen A hA ρ hρ r v)).im =
      -ρ * (‖siteGreen A hA ρ hρ r v‖ ^ 2 +
        ‖spatialTail A hA ρ hρ r v‖ ^ 2) := by
  rw [siteGreen_imaginary, response_norm_split]

theorem siteGreen_zero_iff (v : E) :
    siteGreen A hA ρ hρ r v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hi := siteGreen_imaginary A hA ρ hρ r v
    rw [hv, inner_zero_right, Complex.zero_im] at hi
    have hn : ‖response A hA ρ hρ r v‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hi.symm).resolve_left (neg_ne_zero.mpr hρ)
    have hz : response A hA ρ hρ r v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    have hu : responseDomain A hA ρ hρ r v = 0 := Subtype.ext hz
    have hs := response_source A hA ρ hρ r v
    rw [hu, LinearPMap.map_zero, hz, smul_zero, zero_add] at hs
    have he := congrArg (fun ψ : Whole => ψ r) hs
    simpa using he.symm
  · rintro rfl
    simp [siteGreen]

theorem siteGreen_injective :
    Function.Injective (siteGreen A hA ρ hρ r) := by
  intro v w hvw
  apply sub_eq_zero.mp
  apply (siteGreen_zero_iff A hA ρ hρ r (v - w)).mp
  change (response A hA ρ hρ r (v - w)) r = 0
  rw [_root_.map_sub]
  change siteGreen A hA ρ hρ r v - siteGreen A hA ρ hρ r w = 0
  exact sub_eq_zero.mpr hvw

end Spatial
end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSpatialGreenImaginary
