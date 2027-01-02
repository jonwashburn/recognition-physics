import RecognitionPhysics.Derivation.Foundation.MidpointCalibration

/-! Uniform absolute count errors leave an exact ambiguity on bounded samples.
Unbounded count ratios remove it without any regularity assumption. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

def Samples (F : ℝ → ℝ) (κ ε : ℝ) (S : Set ℚ) : Prop :=
  ∀ q ∈ S, 0 < (q : ℝ) → |F q - 2 / κ * Jcost q| ≤ ε

theorem samples_of_counts {F : ℝ → ℝ} {κ ε : ℝ} (hk : 0 < κ) (hr : Within F κ ε)
    (S : Set ℚ) : Samples F κ ε S :=
  fun q _ hq => count_error hk hr q hq

theorem gain_separation {F : ℝ → ℝ} {g h x ε η : ℝ} (hx : 0 < x)
    (hg : |F x - g * Jcost x| ≤ ε) (hh : |F x - h * Jcost x| ≤ η) :
    |g - h| * Jcost x ≤ ε + η := by
  have he : |g - h| * Jcost x = |(g - h) * Jcost x| := by
    rw [abs_mul, abs_of_nonneg (cost_nonneg hx)]
  rw [he, sub_mul, abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp hg
  obtain ⟨kl, ku⟩ := abs_le.mp hh
  constructor <;> linarith

theorem sample_overlap {κ κ₂ ε : ℝ} (hk : 0 < κ) (hl : 0 < κ₂) (S : Set ℚ) :
    (∃ F, Samples F κ ε S ∧ Samples F κ₂ ε S ∧ Midpoint F 0 ∧ BoundedAtBalance F) ↔
    ∀ q ∈ S, 0 < (q : ℝ) → |2 / κ - 2 / κ₂| * Jcost q ≤ 2 * ε := by
  constructor
  · rintro ⟨F, hf, hg, _, _⟩ q hq hp
    rw [two_mul]
    exact gain_separation hp (hf q hq hp) (hg q hq hp)
  · intro h
    let g := (2 / κ + 2 / κ₂) / 2
    have hg : 0 ≤ g := by unfold g; positivity
    refine ⟨affineCost g 0, ?_, ?_, affine_midpoint hg 0,
      affine_cap g 0 (fun _ _ => le_rfl)⟩
    all_goals
      intro q hq hp
      have hv := h q hq hp
      have hs : |(2 / κ - 2 / κ₂) * Jcost q| ≤ 2 * ε := by
        rw [abs_mul, abs_of_nonneg (cost_nonneg hp)]
        exact hv
      obtain ⟨ha, hb⟩ := abs_le.mp hs
      rw [affineCost, abs_le]
      unfold g
      constructor <;> linarith

theorem finite_overlap {κ κ₂ ε : ℝ} (hk : 0 < κ) (hl : 0 < κ₂) (S : Finset ℚ)
    (hne : S.Nonempty) (hp : ∀ q ∈ S, 0 < (q : ℝ)) :
    ∃ q ∈ S, (∀ r ∈ S, Jcost r ≤ Jcost q) ∧
      ((∃ F, Samples F κ ε S ∧ Samples F κ₂ ε S ∧ Midpoint F 0 ∧ BoundedAtBalance F) ↔
        |2 / κ - 2 / κ₂| * Jcost q ≤ 2 * ε) := by
  obtain ⟨q, hq, hm⟩ := S.exists_max_image (fun r => Jcost r) hne
  refine ⟨q, hq, hm, ?_⟩
  rw [sample_overlap hk hl]
  exact ⟨fun h => h q hq (hp _ hq), fun h r hr _ =>
    (mul_le_mul_of_nonneg_left (hm r hr) (abs_nonneg _)).trans h⟩

theorem unbounded_cost (B : ℝ) : ∃ q : ℚ, 0 < (q : ℝ) ∧ B < Jcost q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * (B + 1)))
  obtain ⟨hl, hu⟩ := max_lt_iff.mp hn
  refine ⟨n, ?_, ?_⟩
  · simpa using hl
  · rw [Rat.cast_natCast, Jcost]
    linarith [inv_pos.mpr hl]

theorem noisy_calibration_unique {F : ℝ → ℝ} {κ κ₂ ε η : ℝ}
    (hk : 0 < κ) (hl : 0 < κ₂) (hf : Within F κ ε) (hg : Within F κ₂ η) : κ = κ₂ := by
  have he : 2 / κ = 2 / κ₂ := by
    by_contra h
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨q, hq, hm⟩ := unbounded_cost ((ε + η) / |2 / κ - 2 / κ₂|)
    rw [div_lt_iff₀ hp, mul_comm] at hm
    exact not_lt_of_ge (gain_separation hq (count_error hk hf q hq) (count_error hl hg q hq)) hm
  field_simp at he
  linarith

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
