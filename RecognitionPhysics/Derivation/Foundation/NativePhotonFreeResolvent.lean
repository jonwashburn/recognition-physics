import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveResolvent

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFreeResolvent

open RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonPhysicalField NativePhotonPositiveResolvent
open scoped ENNReal
noncomputable section

section Diagonal

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

theorem hasSum_sectorNormSq (ψ : FockHilbert H) :
    HasSum (fun n => ‖ψ n‖ ^ 2) (‖ψ‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ

theorem boundedDiagonal_mem (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖) (ψ : FockHilbert H) :
    Memℓp (fun n => T n (ψ n)) 2 := by
  have hs : Summable (fun n => ‖T n (ψ n)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => ?_) ((hasSum_sectorNormSq ψ).mul_left (c ^ 2)).summable
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (T n (ψ n))) (hT n (ψ n)) 2
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

def boundedDiagonalLinear (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖) : FockHilbert H →ₗ[ℂ] FockHilbert H where
  toFun ψ := ⟨(fun n => T n (ψ n)), boundedDiagonal_mem T c hT ψ⟩
  map_add' ψ φ := by
    apply lp.ext
    funext n
    exact map_add (T n) (ψ n) (φ n)
  map_smul' a ψ := by
    apply lp.ext
    funext n
    exact map_smul (T n) a (ψ n)

theorem boundedDiagonalLinear_norm_le (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hc : 0 ≤ c) (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖) (ψ : FockHilbert H) :
    ‖boundedDiagonalLinear T c hT ψ‖ ≤ c * ‖ψ‖ := by
  have hs : ‖boundedDiagonalLinear T c hT ψ‖ ^ 2 ≤ c ^ 2 * ‖ψ‖ ^ 2 := by
    apply hasSum_le _ (hasSum_sectorNormSq (boundedDiagonalLinear T c hT ψ))
      ((hasSum_sectorNormSq ψ).mul_left (c ^ 2))
    intro n
    change ‖T n (ψ n)‖ ^ 2 ≤ c ^ 2 * ‖ψ n‖ ^ 2
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (T n (ψ n))) (hT n (ψ n)) 2
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hc (norm_nonneg _))
  simpa only [← pow_two, mul_pow] using hs

def boundedDiagonal (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hc : 0 ≤ c) (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖) :
    FockHilbert H →L[ℂ] FockHilbert H :=
  (boundedDiagonalLinear T c hT).mkContinuous c
    (boundedDiagonalLinear_norm_le T c hc hT)

theorem boundedDiagonal_apply (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hc : 0 ≤ c) (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖)
    (ψ : FockHilbert H) (n : ℕ) :
    boundedDiagonal T c hc hT ψ n = T n (ψ n) := rfl

theorem boundedDiagonal_norm_le (T : ∀ n, H n →L[ℂ] H n) (c : ℝ)
    (hc : 0 ≤ c) (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖) (ψ : FockHilbert H) :
    ‖boundedDiagonal T c hc hT ψ‖ ≤ c * ‖ψ‖ :=
  boundedDiagonalLinear_norm_le T c hc hT ψ

end Diagonal

def freeResolvent {CE : ℝ} (hCE : 0 ≤ CE) (r : ℝ) (hr : 0 < r) :
    Carrier →L[ℂ] Carrier :=
  boundedDiagonal (fun n => sectorResolvent hCE n r hr) r⁻¹
    (inv_nonneg.mpr hr.le) (fun n x => sectorResolvent_norm_le hCE n r hr x)

theorem freeResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : Carrier) (n : ℕ) :
    freeResolvent hCE r hr ψ n = sectorResolvent hCE n r hr (ψ n) := rfl

theorem freeResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    ‖freeResolvent hCE r hr ψ‖ ≤ r⁻¹ * ‖ψ‖ :=
  boundedDiagonal_norm_le _ _ _ _ ψ

theorem freeResolvent_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    freeResolvent hCE r hr ψ ∈ (freeEnergy hCE).domain := by
  apply (freeEnergy_domain hCE _).mpr
  have he : (fun n => energy hCE n (freeResolvent hCE r hr ψ n)) =
      ⇑(ψ - (r : ℂ) • freeResolvent hCE r hr ψ) := by
    funext n
    change energy hCE n (sectorResolvent hCE n r hr (ψ n)) =
      ψ n - (r : ℂ) • sectorResolvent hCE n r hr (ψ n)
    exact eq_sub_iff_add_eq.mpr (energy_sectorResolvent hCE n r hr (ψ n))
  rw [he]
  exact lp.memℓp _

theorem freeEnergy_freeResolvent {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    freeEnergy hCE ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ =
      ψ - (r : ℂ) • freeResolvent hCE r hr ψ := by
  apply lp.ext
  funext n
  change energy hCE n (sectorResolvent hCE n r hr (ψ n)) =
    ψ n - (r : ℂ) • sectorResolvent hCE n r hr (ψ n)
  exact eq_sub_iff_add_eq.mpr (energy_sectorResolvent hCE n r hr (ψ n))

theorem freeResolvent_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (ψ : (freeEnergy hCE).domain) :
    freeResolvent hCE r hr (freeEnergy hCE ψ + (r : ℂ) • (ψ : Carrier)) = ψ := by
  apply lp.ext
  funext n
  change sectorResolvent hCE n r hr (energy hCE n ((ψ : Carrier) n) +
    (r : ℂ) • (ψ : Carrier) n) = (ψ : Carrier) n
  exact resolvent_shift_apply _ (physical_energy_nonneg_left hCE n) r hr _

theorem freeEnergy_real_shift_surjective {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) :
    Function.Surjective (fun ψ : (freeEnergy hCE).domain =>
      freeEnergy hCE ψ + (r : ℂ) • (ψ : Carrier)) := by
  intro φ
  refine ⟨⟨freeResolvent hCE r hr φ, freeResolvent_mem_domain hCE r hr φ⟩, ?_⟩
  change freeEnergy hCE ⟨_, freeResolvent_mem_domain hCE r hr φ⟩ +
    (r : ℂ) • freeResolvent hCE r hr φ = φ
  rw [freeEnergy_freeResolvent, sub_add_cancel]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFreeResolvent
