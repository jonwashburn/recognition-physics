import RecognitionPhysics.Derivation.Foundation.SharedCalibration

namespace RecognitionPhysics.Derivation.Foundation.CalibrationExtremes

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration CalibrationBand SharedCalibration

theorem shifted_within {κ ε e : ℝ} (hk : 0 < κ) (he : |e| ≤ ε) :
    Within (affineCost (2 / κ) e) κ ε := by
  intro a b ha hb
  rw [reading_eq hk (by exact_mod_cast ha) (by exact_mod_cast hb), affineCost]
  rwa [add_sub_cancel_left]

theorem envelope {F : ℝ → ℝ} {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U)
    (he : 0 ≤ ε) (hf : Bracketed F) (hr : Varying F L U ε) :
    ∀ x, 0 < x → affineCost (2 / U) (-ε) x ≤ F x ∧ F x ≤ affineCost (2 / L) ε x := by
  simpa only [Band, affineCost, sub_eq_add_neg] using (varying_iff hL ho he hf).1 hr

/-- Each endpoint is attained simultaneously on the whole positive axis by
    one continuous, ordered report with one shared calibration. -/
theorem endpoints {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) :
    (Ordered (affineCost (2 / U) (-ε)) ∧ Within (affineCost (2 / U) (-ε)) U ε) ∧
    (Ordered (affineCost (2 / L) ε) ∧ Within (affineCost (2 / L) ε) L ε) := by
  have hu := hL.trans_le ho
  refine ⟨⟨affine_ordered (by positivity) _, shifted_within hu ?_⟩,
    ⟨affine_ordered (by positivity) _, shifted_within hL ?_⟩⟩
  · simp [abs_of_nonneg he]
  · simp [abs_of_nonneg he]

/-- The best pointwise
    absolute bound is the larger distance to the two attainable endpoints. -/
def radius (L U ε x : ℝ) : ℝ :=
  max (Jcost x - affineCost (2 / U) (-ε) x) (affineCost (2 / L) ε x - Jcost x)

theorem radius_iff {L U ε x t : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε)
    (hx : 0 < x) :
    (∀ F, Ordered F → (∃ κ ∈ Set.Icc L U, Within F κ ε) → |F x - Jcost x| ≤ t) ↔
      radius L U ε x ≤ t := by
  rw [radius, max_le_iff]
  constructor
  · intro h
    obtain ⟨⟨hl, hlw⟩, ⟨hu, huw⟩⟩ := endpoints hL ho he
    have h₁ := (abs_le.mp (h _ hl ⟨U, ⟨ho, le_rfl⟩, hlw⟩)).1
    have h₂ := (abs_le.mp (h _ hu ⟨L, ⟨le_rfl, ho⟩, huw⟩)).2
    exact ⟨by linarith, h₂⟩
  · rintro ⟨h₁, h₂⟩ F hf ⟨κ, hk, hr⟩
    have hb := envelope hL ho he (ordered_bracketed hf) (shared_varying hk hr) x hx
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end

end RecognitionPhysics.Derivation.Foundation.CalibrationExtremes
