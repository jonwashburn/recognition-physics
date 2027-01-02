import RecognitionPhysics.Derivation.Constants.RecognitionThreshold

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open RecognitionPhysics.Foundation.GoldenScaling
variable {H : Type*} [AddCommGroup H]

/-- A cut contains the balance value and excludes every strictly larger
attainable value. -/
def Cut (L : H →+ ℝ) (e : H) (t : ℝ) : Prop :=
  L e ≤ t ∧ ∀ z : H, 0 < L z → t < L e + L z

def byCut (L : H →+ ℝ) (t : ℝ) : H →+ ℝ where
  toFun x := L x / t
  map_zero' := by simp
  map_add' := by intro x y; rw [map_add, add_div]

theorem cut_iff {L : H →+ ℝ} {e : H} {b t : ℝ} (hb : Balanced b (L e))
    (ht : 0 < t) : ThresholdAgreement b L (byCut L t) ↔ Cut L e t := by
  rw [threshold_iff hb]
  change (∀ x, L e < L x ↔ 1 < L x / t) ↔ _
  simp only [lt_div_iff₀ ht, one_mul]
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun hlt => lt_irrefl _ ((h e).mpr hlt)), ?_⟩
    intro z hz
    rw [← map_add]
    exact (h _).mp (by rw [map_add]; linarith)
  · rintro ⟨he, h⟩ x
    constructor
    · intro hx
      have hcut := h (x-e) (by rw [map_sub]; linarith)
      rw [map_sub] at hcut
      linarith
    · exact lt_of_le_of_lt he

theorem cut_identified {L : H →+ ℝ} {e : H} {t : ℝ} (he : 0 < L e)
    (ht : 0 < t) : L e / byCut L t e = t := by
  change L e / (L e / t) = t
  field_simp

/-- Exact classification of every additive reading that passes the binary
test. No continuity, density, or sign preservation is assumed. -/
theorem cuts_classify {L M : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    ThresholdAgreement b L M ↔ ∃! t : ℝ, Cut L e t ∧ M = byCut L t := by
  constructor
  · intro h
    have hm := threshold_preserves hb h
    have he := hb.1
    have hp := hm e he
    have eq : M = byCut L (L e / M e) := by
      ext x
      change M x = L x / (L e / M e)
      rw [scalar_of_positive L M e he hm x]
      field_simp
    have hc := (cut_iff hb (div_pos he hp)).mp (eq ▸ h)
    refine ⟨_, ⟨hc, eq⟩, ?_⟩
    rintro t ⟨hcut, rfl⟩
    exact (cut_identified he (lt_of_lt_of_le he hcut.1)).symm
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    exact (cut_iff hb (lt_of_lt_of_le hb.1 ht.1)).mpr ht

theorem step_iff_cut {L : H →+ ℝ} {e : H} {t : ℝ}
    (ht : 0 < t) :
    SameStep (byCut L t) e ↔ t = L e := by
  change L e / t = 1 ↔ t = L e
  rw [div_eq_one_iff_eq (ne_of_gt ht), eq_comm]

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
