import RecognitionPhysics.Derivation.Foundation.NativePhotonFreeResolvent
import RecognitionPhysics.Derivation.Foundation.NativePhotonFieldRelativeBound

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSourceResolvent

open NativePhotonPhysicalField NativePhotonFreeResolvent
open NativePhotonWeightedInsertion NativePhotonFieldRelativeBound
noncomputable section

theorem freeEnergy_freeResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
      freeResolvent_mem_domain hCE r hr ψ⟩‖ ≤ 2 * ‖ψ‖ := by
  rw [freeEnergy_freeResolvent]
  calc
    ‖ψ - (r : ℂ) • freeResolvent hCE r hr ψ‖ ≤
        ‖ψ‖ + ‖(r : ℂ) • freeResolvent hCE r hr ψ‖ := norm_sub_le _ _
    _ = ‖ψ‖ + r * ‖freeResolvent hCE r hr ψ‖ := by
      rw [norm_smul, Complex.norm_of_nonneg hr.le]
    _ ≤ ‖ψ‖ + r * (r⁻¹ * ‖ψ‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (freeResolvent_norm_le hCE r hr ψ) hr.le)
    _ = 2 * ‖ψ‖ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne']; ring

def freeResolventOnDomain {CE : ℝ} (hCE : 0 ≤ CE) (r : ℝ) (hr : 0 < r) :
    Carrier →ₗ[ℂ] (freeEnergy hCE).domain :=
  (freeResolvent hCE r hr).toLinearMap.codRestrict (freeEnergy hCE).domain
    (freeResolvent_mem_domain hCE r hr)

def sourceResolventLinear {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (r : ℝ) (hr : 0 < r) : Carrier →ₗ[ℂ] Carrier :=
  (sourceFieldOnFree hCE z).comp (freeResolventOnDomain hCE r hr)

theorem sourceResolventLinear_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε)
    (ψ : Carrier) :
    ‖sourceResolventLinear hCE z r hr ψ‖ ≤
      (2 * ε + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * r⁻¹) *
        ‖ψ‖ := by
  let C : ℝ := ‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _)
    (div_nonneg (sq_nonneg _) hε.le)
  have h := sourceField_norm_le hCE z (freeResolventOnDomain hCE r hr ψ) ε hε
  change ‖sourceResolventLinear hCE z r hr ψ‖ ≤
    ε * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
      freeResolvent_mem_domain hCE r hr ψ⟩‖ +
      C * ‖freeResolvent hCE r hr ψ‖ at h
  calc
    ‖sourceResolventLinear hCE z r hr ψ‖ ≤
        ε * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
          freeResolvent_mem_domain hCE r hr ψ⟩‖ +
          C * ‖freeResolvent hCE r hr ψ‖ := h
    _ ≤ ε * (2 * ‖ψ‖) + C * (r⁻¹ * ‖ψ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (freeEnergy_freeResolvent_norm_le hCE r hr ψ) hε.le)
        (mul_le_mul_of_nonneg_left (freeResolvent_norm_le hCE r hr ψ) hC)
    _ = (2 * ε + C * r⁻¹) * ‖ψ‖ := by ring

def sourceResolvent {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  (sourceResolventLinear hCE z r hr).mkContinuous
    (2 * 1 + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / 1) * r⁻¹)
    (sourceResolventLinear_norm_le hCE z r hr 1 zero_lt_one)

theorem sourceResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    sourceResolvent hCE z r hr ψ = sourceFieldOnFree hCE z
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := rfl

theorem sourceResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ‖sourceResolvent hCE z r hr‖ ≤
      2 * ε + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * r⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact add_nonneg (mul_nonneg (by norm_num) hε.le)
      (mul_nonneg (add_nonneg (norm_nonneg _)
        (div_nonneg (sq_nonneg _) hε.le)) (inv_nonneg.mpr hr.le))
  · exact sourceResolventLinear_norm_le hCE z r hr ε hε

theorem freeResolvent_opNorm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) : ‖freeResolvent hCE r hr‖ ≤ r⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    (freeResolvent_norm_le hCE r hr)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSourceResolvent
