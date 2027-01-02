import RecognitionPhysics.Derivation.Constants.RecognitionThresholdCuts
import RecognitionPhysics.Derivation.Constants.RecognitionGravityFreedom

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

variable {H : Type*} [AddCommGroup H]

def Fine (L : H →+ ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ z, 0 < L z ∧ L z < ε

theorem cut_exact_iff (L : H →+ ℝ) (e : H) :
    (∀ t, Cut L e t → t = L e) ↔ Fine L := by
  constructor
  · intro h ε hε
    by_contra! hgap
    have hc : Cut L e (L e + ε/2) :=
      ⟨by linarith, fun z hz => by linarith [hgap z hz]⟩
    linarith [h _ hc]
  · intro hf t ht
    apply le_antisymm _ ht.1
    by_contra! hlt
    obtain ⟨z, hz, hu⟩ := hf (t - L e) (by linarith)
    linarith [ht.2 z hz]

theorem step_forced_iff {L : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    (∀ M, ThresholdAgreement b L M → SameStep M e) ↔ Fine L := by
  rw [← cut_exact_iff L e]
  constructor
  · intro h t ht
    have hp := lt_of_lt_of_le hb.1 ht.1
    exact (step_iff_cut hp).mp (h _ ((cut_iff hb hp).mpr ht))
  · intro h M hm
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := (cuts_classify hb).mp hm
    exact (step_iff_cut (lt_of_lt_of_le hb.1 ht.1)).mpr (h _ ht)

theorem unique_threshold_iff {L : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    (∃! M, ThresholdAgreement b L M) ↔ Fine L := by
  obtain ⟨N, ⟨hn, hs⟩, hu⟩ := unique_native hb
  have ht := native_threshold hb hn hs
  rw [← step_forced_iff hb]
  constructor
  · intro h M hm
    exact (h.unique hm ht).symm ▸ hs
  · exact fun h => ⟨N, ht, fun M hm => hu M ⟨threshold_preserves hb hm, h M hm⟩⟩

theorem gravity_forced_iff {L : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    (∀ M, ThresholdAgreement b L M → gravityAt (M e) = G) ↔ Fine L := by
  rw [← step_forced_iff hb]
  exact forall_congr' (fun M => forall_congr' (fun h =>
    gravity_bridge_iff hb (threshold_preserves hb h)))

theorem discrete_cut {L : H →+ ℝ} {e z : H} (hz : 0 < L z)
    (hmin : ∀ w, 0 < L w → L z ≤ L w) (t : ℝ) :
    Cut L e t ↔ L e ≤ t ∧ t < L e + L z := by
  constructor
  · exact fun h => ⟨h.1, h.2 z hz⟩
  · exact fun h => ⟨h.1, fun w hw => lt_of_lt_of_le h.2 (by linarith [hmin w hw])⟩

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
