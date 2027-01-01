import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFiniteClockContact
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointContactEnergy
open NativeSelfAdjointFiniteClockContact NativeSelfAdjointFlowGroup
open NativeSelfAdjointFlowDomain
open scoped InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 16000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def quadraticEnergy (C : E →L[ℂ] E) (x : E) : ℝ := (inner ℂ x (C x)).re

theorem quadraticEnergy_abs_le (C : E →L[ℂ] E) (x : E) :
    |quadraticEnergy C x| ≤ ‖C‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖inner ℂ x (C x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖C x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖C‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (C.le_opNorm x) (norm_nonneg x)
    _ = _ := by ring

theorem scaled_quadraticEnergy_abs_le (C : E →L[ℂ] E) (g : ℝ) (x : E) :
    |g * quadraticEnergy C x| ≤ |g| * ‖C‖ * ‖x‖^2 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (quadraticEnergy_abs_le C x) (abs_nonneg g)).trans_eq
    (by ring)

theorem conjugateContact_norm (U : E ≃ₗᵢ[ℂ] E) (C : E →L[ℂ] E) :
    ‖conjugateContact U C‖ = ‖C‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
    intro x
    rw [conjugateContact_apply, U.norm_map]
    simpa only [U.symm.norm_map] using C.le_opNorm (U.symm x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [conjugateContact_apply, U.symm_apply_apply, U.norm_map] using
      (conjugateContact U C).le_opNorm (U x)

theorem scaledContact_norm (C : E →L[ℂ] E) (g : ℝ) :
    ‖(g : ℂ) • C‖ = |g| * ‖C‖ := by simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]

def evolvedDomain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y)) (g t : ℝ)
    (x : A.domain) : A.domain :=
  ⟨unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t) (x : E),
    unitaryFlow_mem_domain (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t) x⟩

theorem evolvedDomain_coe (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y)) (g t : ℝ) (x : A.domain) :
    (evolvedDomain A hA C hC g t x : E) =
      unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t) (x : E) := rfl

theorem evolvedDomain_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (C : E →L[ℂ] E)
    (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y)) (g t : ℝ) (x : A.domain) :
    ‖(evolvedDomain A hA C hC g t x : E)‖ = ‖(x : E)‖ :=
  (unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t)).norm_map _

theorem original_energy_change_funded (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (C : E →L[ℂ] E) (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y))
    (g t : ℝ) (x : A.domain) :
    (inner ℂ (evolvedDomain A hA C hC g t x : E)
        (A (evolvedDomain A hA C hC g t x))).re - (inner ℂ (x : E) (A x)).re =
      g * (quadraticEnergy C (x : E) - quadraticEnergy C (evolvedDomain A hA C hC g t x)) := by
  have hc : (inner ℂ (evolvedDomain A hA C hC g t x : E)
      (generator A C g (evolvedDomain A hA C hC g t x))).re =
      (inner ℂ (x : E) (generator A C g x)).re := by
    unfold evolvedDomain
    rw [unitaryFlow_generator_commute]
    exact congrArg Complex.re
      ((unitaryFlow (generator A C g) (generator_isSelfAdjoint A hA C hC g) (-t)).inner_map_map _ _)
  have hi := generator_energy A C g x
  have he := generator_energy A C g (evolvedDomain A hA C hC g t x)
  unfold quadraticEnergy
  linarith

theorem original_energy_change_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (C : E →L[ℂ] E) (hC : ∀ x y, inner ℂ (C x) y = inner ℂ x (C y))
    (g t : ℝ) (x : A.domain) :
    |(inner ℂ (evolvedDomain A hA C hC g t x : E)
        (A (evolvedDomain A hA C hC g t x))).re - (inner ℂ (x : E) (A x)).re| ≤
      2 * |g| * ‖C‖ * ‖(x : E)‖^2 := by
  rw [original_energy_change_funded A hA C hC g t x, abs_mul]
  have ht : |quadraticEnergy C (x : E) - quadraticEnergy C (evolvedDomain A hA C hC g t x)| ≤
      |quadraticEnergy C (x : E)| + |quadraticEnergy C (evolvedDomain A hA C hC g t x)| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le
      (quadraticEnergy C (x : E)) (quadraticEnergy C (evolvedDomain A hA C hC g t x))
  have hy := quadraticEnergy_abs_le C (evolvedDomain A hA C hC g t x)
  rw [evolvedDomain_norm] at hy
  have hb := ht.trans (add_le_add (quadraticEnergy_abs_le C (x : E)) hy)
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg g)).trans_eq (by ring)

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointContactEnergy
