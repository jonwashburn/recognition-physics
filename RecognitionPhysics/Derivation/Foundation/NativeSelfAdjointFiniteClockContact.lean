import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointResidualBound
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFiniteClockContact
open NativePhotonCoupledOperator NativeSelfAdjointFlowGroup
open NativeSelfAdjointResidualBound
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 16000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def conjugateContact (U : E ≃ₗᵢ[ℂ] E) (C : E →L[ℂ] E) : E →L[ℂ] E :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateContact_apply (U : E ≃ₗᵢ[ℂ] E) (C : E →L[ℂ] E) (x : E) :
    conjugateContact U C x = U (C (U.symm x)) := rfl

theorem conjugateContact_symmetric (U : E ≃ₗᵢ[ℂ] E) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y)) (x y : E) :
    inner ℂ (conjugateContact U C x) y = inner ℂ x (conjugateContact U C y) := by
  change inner ℂ (U (C (U.symm x))) y = inner ℂ x (U (C (U.symm y)))
  conv_lhs => rw [← U.apply_symm_apply y, U.inner_map_map]
  conv_rhs => rw [← U.apply_symm_apply x, U.inner_map_map]
  exact hC _ _

theorem conjugateContact_eigen (U : E ≃ₗᵢ[ℂ] E) (C : E →L[ℂ] E)
    (x : E) (w : ℝ) (hx : C x = (w : ℂ) • x) :
    conjugateContact U C (U x) = (w : ℂ) • U x := by
  rw [conjugateContact_apply, U.symm_apply_apply, hx, map_smul]

def generator (A : E →ₗ.[ℂ] E) (C : E →L[ℂ] E) (g : ℝ) : E →ₗ.[ℂ] E :=
  boundedPerturb A ((g : ℂ) • C)

theorem generator_domain (A : E →ₗ.[ℂ] E) (C : E →L[ℂ] E) (g : ℝ) :
    (generator A C g).domain = A.domain := rfl

theorem generator_isSelfAdjoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (C : E →L[ℂ] E) (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y)) (g : ℝ) :
    IsSelfAdjoint (generator A C g) := by
  apply boundedPerturb_isSelfAdjoint A hA
  intro x y
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
    hC]
  simp

theorem generator_eigen_residual (A : E →ₗ.[ℂ] E) (C : E →L[ℂ] E)
    (g w : ℝ) (x : A.domain) (hx : C (x : E) = (w : ℂ) • (x : E)) :
    generator A C g x - ((g*w : ℝ) : ℂ) • (x : E) = A x := by
  change A x + (g : ℂ) • C (x : E) - ((g*w : ℝ) : ℂ) • (x : E) = A x
  rw [hx, smul_smul, Complex.ofReal_mul, add_sub_cancel_right]

theorem finite_spectral_error {ι : Type*} [Fintype ι]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y))
    (g t : ℝ) (w : ι → ℝ) (x : ι → A.domain)
    (hx : ∀ j, C (x j : E) = (w j : ℂ) • (x j : E)) :
    ‖unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t)
      (∑ j, (x j : E)) - ∑ j, phase (g*w j) (-t) • (x j : E)‖ ≤
      |t| * ∑ j, ‖A (x j)‖ := by
  let T := generator A C g
  have hT := generator_isSelfAdjoint A hA C hC g
  have he (j : ι) := residual_bound T hT (x j) (g*w j) (-t)
  have hb (j : ι) :
      ‖unitaryFlow T hT (-t) (x j : E) - phase (g*w j) (-t) • (x j : E)‖ ≤
        |t| * ‖A (x j)‖ := by
    simpa only [T, generator_eigen_residual A C g (w j) (x j) (hx j), abs_neg] using he j
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖unitaryFlow T hT (-t) (x j : E) -
      phase (g*w j) (-t) • (x j : E)‖ := norm_sum_le _ _
    _ ≤ ∑ j, |t| * ‖A (x j)‖ := Finset.sum_le_sum fun j _ => hb j
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem scaled_phase (g w tau : ℝ) (hg : g ≠ 0) :
    phase (g*w) (-(tau/g)) = phase w (-tau) := by
  have he : (g*w)*(-(tau/g)) = w*(-tau) := by field_simp [hg]
  rw [phase, phase, he]

theorem scaled_time_error {ι : Type*} [Fintype ι]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y))
    (g tau : ℝ) (hg : 0 < g) (w : ι → ℝ) (x : ι → A.domain)
    (hx : ∀ j, C (x j : E) = (w j : ℂ) • (x j : E)) :
    ‖unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-(tau/g))
      (∑ j, (x j : E)) - ∑ j, phase (w j) (-tau) • (x j : E)‖ ≤
      (|tau|/g) * ∑ j, ‖A (x j)‖ := by
  have he := finite_spectral_error A hA C hC g (tau/g) w x hx
  simpa only [scaled_phase g _ tau (ne_of_gt hg), abs_div, abs_of_pos hg] using he

theorem generator_energy (A : E →ₗ.[ℂ] E) (C : E →L[ℂ] E)
    (g : ℝ) (x : A.domain) :
    (inner ℂ (x : E) (generator A C g x)).re =
      (inner ℂ (x : E) (A x)).re + g * (inner ℂ (x : E) (C (x : E))).re := by
  change (inner ℂ (x : E) (A x + (g : ℂ) • C (x : E))).re = _
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFiniteClockContact
