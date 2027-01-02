import RecognitionPhysics.Derivation.Foundation.CountEnvelope

/-! Extend the public count apparatus to every positive real. Distinct
calibrations may be used at different counts in the interval theorem. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

theorem count_error {F : ℝ → ℝ} {κ ε : ℝ} (hk : 0 < κ) (hr : Within F κ ε)
    (q : ℚ) (hq : 0 < (q : ℝ)) : |F q - 2 / κ * Jcost q| ≤ ε := by
  obtain ⟨a, b, ha, hb, he⟩ := positive_counts q hq
  have hh := hr a b ha hb
  rw [reading_eq hk (by exact_mod_cast ha) (by exact_mod_cast hb)] at hh
  rwa [he]

theorem interval_recovery {F : ℝ → ℝ} {L U ε δ : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (he : 0 ≤ ε) (hr : Varying F L U ε) (hm : Midpoint F δ) (hb : BoundedAtBalance F) :
    ∀ x, 0 < x → Band F L U (ε + 2 * δ) x := by
  intro x hx
  have hh (q : ℚ) (hq : 0 < (q : ℝ)) :
      affineCost (2 / U) (-ε) q ≤ F q ∧ F q ≤ affineCost (2 / L) ε q := by
    obtain ⟨a, b, ha, hb, heq⟩ := positive_counts q hq
    obtain ⟨k, hk, hn⟩ := hr a b ha hb
    rw [reading_eq (hL.trans_le hk.1) (by exact_mod_cast ha) (by exact_mod_cast hb), ← heq] at hn
    have hi := (band_iff hL ho he hq).mpr ⟨k, hk, hn⟩
    simpa only [Band, affineCost, sub_eq_add_neg] using hi
  have hs := isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi 0 from hx)
  have hhx := extend_envelope hm hb hx ((affine_continuous _ _).continuousAt hs)
    ((affine_continuous _ _).continuousAt hs) hh
  simp only [affineCost] at hhx
  exact ⟨by linarith [hhx.1], by linarith [hhx.2]⟩

theorem common_recovery {F : ℝ → ℝ} {κ ε δ : ℝ} (hk : 0 < κ) (he : 0 ≤ ε)
    (hr : Within F κ ε) (hm : Midpoint F δ) (hb : BoundedAtBalance F) :
    FitsGain F (ε + 2 * δ) (2 / κ) := by
  intro x hx
  have hh := interval_recovery hk le_rfl he (shared_varying ⟨le_rfl, le_rfl⟩ hr) hm hb x hx
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem exact_iff {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ} (hr : ReportsNativeLinear F κ) :
    (∀ x, 0 < x → F x = 2 / κ * Jcost x) ↔ Midpoint F 0 ∧ BoundedAtBalance F := by
  constructor
  · intro h
    constructor
    · intro u v
      rw [h _ (Real.exp_pos _), h _ (Real.exp_pos _), h _ (Real.exp_pos _)]
      linarith [mul_le_mul_of_nonneg_left (cost_midpoint u v)
        (show 0 ≤ 2 / κ by positivity)]
    · apply affine_cap (2 / κ) 0
      intro x hx
      rw [h x hx, affineCost, add_zero]
  · rintro ⟨hm, hb⟩ x hx
    have hh := common_recovery hk le_rfl ((zero_error F κ).mpr hr) hm hb x hx
    simpa only [mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] using hh

theorem scale_by_counts {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ}
    (hr : ReportsNativeLinear F κ) (hm : Midpoint F 0) (hb : BoundedAtBalance F) :
    ∀ x, 0 < x → F x = 4 * F 2 * Jcost x := by
  rw [at_two hk hr]
  exact (exact_iff hk hr).mpr ⟨hm, hb⟩

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
