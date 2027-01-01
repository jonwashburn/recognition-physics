import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveResolvent

open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def positiveShift (B : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  B + (r : ℂ) • ContinuousLinearMap.id ℂ E

theorem positiveShift_apply (B : E →L[ℂ] E) (r : ℝ) (x : E) :
    positiveShift B r x = B x + (r : ℂ) • x := rfl

theorem positiveShift_inner (B : E →L[ℂ] E) (r : ℝ) (x : E) :
    (inner ℂ (positiveShift B r x) x).re =
      (inner ℂ (B x) x).re + r * ‖x‖ ^ 2 := by
  rw [positiveShift_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem positiveShift_coercive (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) (x : E) :
    r * ‖x‖ ≤ ‖positiveShift B r x‖ := by
  have hq : r * ‖x‖ ^ 2 ≤ (inner ℂ (positiveShift B r x) x).re := by
    rw [positiveShift_inner]
    linarith [hB x]
  have hc := re_inner_le_norm (𝕜 := ℂ) (positiveShift B r x) x
  change (inner ℂ (positiveShift B r x) x).re ≤ ‖positiveShift B r x‖ * ‖x‖ at hc
  by_cases hx : x = 0
  · subst x
    simp only [norm_zero, mul_zero, map_zero, le_refl]
  · have hxpos := norm_pos_iff.mpr hx
    nlinarith

theorem positiveShift_isUnit (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) :
    IsUnit (positiveShift B r) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (positiveShift B r) (c := ⟨r, hr.le⟩) (by exact hr)
  intro x
  change ‖x‖ ^ 2 * r ≤ ‖inner ℂ (positiveShift B r x) x‖
  calc
    ‖x‖ ^ 2 * r ≤ (inner ℂ (positiveShift B r x) x).re := by
      rw [positiveShift_inner]
      nlinarith [hB x]
    _ ≤ ‖inner ℂ (positiveShift B r x) x‖ := Complex.re_le_norm _

def positiveResolvent (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) : E →L[ℂ] E :=
  ↑(positiveShift_isUnit B hB r hr).unit⁻¹

theorem shift_mul_resolvent (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) :
    positiveShift B r * positiveResolvent B hB r hr = 1 :=
  (positiveShift_isUnit B hB r hr).mul_val_inv

theorem resolvent_mul_shift (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) :
    positiveResolvent B hB r hr * positiveShift B r = 1 :=
  (positiveShift_isUnit B hB r hr).val_inv_mul

theorem shift_resolvent_apply (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) (x : E) :
    B (positiveResolvent B hB r hr x) +
      (r : ℂ) • positiveResolvent B hB r hr x = x := by
  exact congrArg (fun T : E →L[ℂ] E => T x) (shift_mul_resolvent B hB r hr)

theorem resolvent_shift_apply (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) (x : E) :
    positiveResolvent B hB r hr (B x + (r : ℂ) • x) = x := by
  exact congrArg (fun T : E →L[ℂ] E => T x) (resolvent_mul_shift B hB r hr)

theorem positiveResolvent_norm_le (B : E →L[ℂ] E)
    (hB : ∀ x, 0 ≤ (inner ℂ (B x) x).re) (r : ℝ) (hr : 0 < r) (x : E) :
    ‖positiveResolvent B hB r hr x‖ ≤ r⁻¹ * ‖x‖ := by
  have hc := positiveShift_coercive B hB r hr (positiveResolvent B hB r hr x)
  rw [positiveShift_apply, shift_resolvent_apply] at hc
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hr).mpr
  simpa only [mul_comm] using hc

theorem physical_energy_nonneg_left {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (x : NativePhotonPhysicalField.Sector n) :
    0 ≤ (inner ℂ (NativePhotonPhysicalField.energy hCE n x) x).re := by
  change 0 ≤ RCLike.re (inner ℂ (NativePhotonPhysicalField.energy hCE n x) x)
  rw [inner_re_symm]
  exact NativePhotonPhysicalField.energy_nonneg hCE n x

def sectorResolvent {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    NativePhotonPhysicalField.Sector n →L[ℂ] NativePhotonPhysicalField.Sector n :=
  positiveResolvent (NativePhotonPhysicalField.energy hCE n)
    (physical_energy_nonneg_left hCE n) r hr

theorem sectorResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (r : ℝ) (hr : 0 < r) (x : NativePhotonPhysicalField.Sector n) :
    ‖sectorResolvent hCE n r hr x‖ ≤ r⁻¹ * ‖x‖ :=
  positiveResolvent_norm_le _ (physical_energy_nonneg_left hCE n) r hr x

theorem energy_sectorResolvent {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (r : ℝ) (hr : 0 < r) (x : NativePhotonPhysicalField.Sector n) :
    NativePhotonPhysicalField.energy hCE n (sectorResolvent hCE n r hr x) +
      (r : ℂ) • sectorResolvent hCE n r hr x = x :=
  shift_resolvent_apply _ (physical_energy_nonneg_left hCE n) r hr x

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveResolvent
