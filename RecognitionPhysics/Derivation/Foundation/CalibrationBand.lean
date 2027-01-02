import RecognitionPhysics.Derivation.Foundation.LiteralCalibration

namespace RecognitionPhysics.Derivation.Foundation.CalibrationBand

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration

/-- Additive error is in the raw report before any normalization. -/
def Within (F : ℝ → ℝ) (κ ε : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → |F ((a : ℝ) / b) - reading κ a b| ≤ ε

def Varying (F : ℝ → ℝ) (L U ε : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ κ ∈ Set.Icc L U,
    |F ((a : ℝ) / b) - reading κ a b| ≤ ε

def Band (F : ℝ → ℝ) (L U ε x : ℝ) : Prop :=
  2 / U * Jcost x - ε ≤ F x ∧ F x ≤ 2 / L * Jcost x + ε

theorem shared_varying {F : ℝ → ℝ} {L U κ ε : ℝ}
    (hk : κ ∈ Set.Icc L U) (h : Within F κ ε) : Varying F L U ε :=
  fun a b ha hb => ⟨κ, hk, h a b ha hb⟩

theorem zero_error (F : ℝ → ℝ) (κ : ℝ) : Within F κ 0 ↔ ReportsNativeLinear F κ := by
  simp [Within, ReportsNativeLinear, reading, sub_eq_zero]

theorem gain_interval {L U κ : ℝ} (hL : 0 < L) (hk : κ ∈ Set.Icc L U) :
    2 / κ ∈ Set.Icc (2 / U) (2 / L) :=
  ⟨div_le_div_of_nonneg_left (by norm_num) (hL.trans_le hk.1) hk.2,
    div_le_div_of_nonneg_left (by norm_num) hL hk.1⟩

theorem realize_gain {L U g : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hg : g ∈ Set.Icc (2 / U) (2 / L)) : ∃ κ ∈ Set.Icc L U, 2 / κ = g := by
  have hp : 0 < g := lt_of_lt_of_le (by positivity) hg.1
  refine ⟨2 / g, ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hL).1 hg.2
  · rw [mul_comm]
    exact (div_le_iff₀ hU).1 hg.1
  · field_simp

theorem band_iff {F : ℝ → ℝ} {L U ε x : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (he : 0 ≤ ε) (hx : 0 < x) :
    Band F L U ε x ↔ ∃ κ ∈ Set.Icc L U, |F x - 2 / κ * Jcost x| ≤ ε := by
  have hj := cost_nonneg hx
  have hu := hL.trans_le ho
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases hl : F x ≤ 2 / U * Jcost x
    · exact ⟨U, ⟨ho, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    by_cases hh : 2 / L * Jcost x ≤ F x
    · exact ⟨L, ⟨le_rfl, ho⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hp : 0 < Jcost x := by
      rcases hj.eq_or_lt with hz | hp
      · rw [← hz, mul_zero] at hl hh
        linarith
      · exact hp
    obtain ⟨κ, hk, hc⟩ := realize_gain hL hu
      (show F x / Jcost x ∈ Set.Icc (2 / U) (2 / L) from
        ⟨(le_div_iff₀ hp).2 (le_of_not_ge hl), (div_le_iff₀ hp).2 (le_of_not_ge hh)⟩)
    refine ⟨κ, hk, ?_⟩
    rwa [hc, div_mul_cancel₀ _ hp.ne.symm, sub_self, abs_zero]
  · rintro ⟨κ, hk, h⟩
    have h₁ := mul_le_mul_of_nonneg_right (gain_interval hL hk).1 hj
    have h₂ := mul_le_mul_of_nonneg_right (gain_interval hL hk).2 hj
    rw [abs_le] at h
    exact ⟨by linarith, by linarith⟩

theorem varying_iff {F : ℝ → ℝ} {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (he : 0 ≤ ε) (hF : Bracketed F) :
    Varying F L U ε ↔ ∀ x, 0 < x → Band F L U ε x := by
  constructor
  · intro h
    have hr (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Band F L U ε ((a : ℝ) / b) := by
      have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
      have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
      obtain ⟨κ, hk, hm⟩ := h a b ha hb
      rw [reading_eq (hL.trans_le hk.1) h₁ h₂] at hm
      exact (band_iff hL ho he (div_pos h₁ h₂)).2 ⟨κ, hk, hm⟩
    simpa only [Band, affineCost, sub_eq_add_neg] using extend_band hF
      (affine_continuous (2 / U) (-ε)) (affine_continuous (2 / L) ε)
      (fun a b ha hb => by
        simpa only [Band, affineCost, sub_eq_add_neg] using hr a b ha hb)
  · intro h a b ha hb
    have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
    have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
    have hx := div_pos h₁ h₂
    obtain ⟨κ, hk, hm⟩ := (band_iff hL ho he hx).1 (h _ hx)
    exact ⟨κ, hk, by rwa [reading_eq (hL.trans_le hk.1) h₁ h₂]⟩

end

end RecognitionPhysics.Derivation.Foundation.CalibrationBand
