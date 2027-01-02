import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassSystem

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoMassRange NeutrinoFeasibility
open NeutrinoMassCandidates NeutrinoMassRegion NeutrinoMassSystem NeutrinoIntervalWitnesses

def options (l u : Gaps) (w : Weights) (L U : ℝ) :=
  {s | Candidate (system l u w L U) s}

theorem finite_options (l u : Gaps) (w : Weights) (L U : ℝ) :
    (options l u w L U).Finite := candidates_finite _

theorem option_fits {l u : Gaps} {w : Weights} {L U : ℝ} {s : SquaredSpectrum}
    (h : s ∈ options l u w L U) : Joint l u w L U s :=
  ((system_iff _ _ _ _ _ s).mp h.1).1

theorem raise_sum {l u : Gaps} {w : Weights} {L U m : ℝ} {s : SquaredSpectrum}
    (hw : total w = 0) (hs : Joint l u w L U s) (hm : massSum s ≤ m) :
    ∃ t, Joint l u w L U t ∧ massSum t = m := by
  let t := shift s (m ^ 2)
  have ht : m ≤ massSum t := by
    calc
      m ≤ |m| := le_abs_self _
      _ = Real.sqrt (m ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ masses t 0 := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hs.1 0))
      _ ≤ massSum t := Finset.single_le_sum (f := masses t)
        (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ 0)
  obtain ⟨r, hl, _, he⟩ := sum_intermediate hm ht
  have h : blend s t r = shift s (r * m ^ 2) := by
    funext i
    unfold t blend shift
    ring
  rw [h] at he
  exact ⟨_, translated hw hs (fun i => add_nonneg (hs.1 i) (mul_nonneg hl (sq_nonneg _))), he⟩

theorem sharp_options {l u : Gaps} {w : Weights} {L U : ℝ}
    (hne : ∃ s, Joint l u w L U s) :
    ∃ p ∈ options l u w L U, ∃ q ∈ options l u w L U,
      ∀ s, Joint l u w L U s → massSum p ≤ massSum s ∧
        (total w ≠ 0 → massSum s ≤ massSum q) := by
  obtain ⟨s, hs⟩ := hne
  have h : (region (system l u w L U)).Nonempty := by
    by_cases hw : total w = 0
    · exact ⟨_, (translate_down hw hs).1⟩
    · exact ⟨s, (system_iff _ _ _ _ _ s).mpr ⟨hs, response_cap hw hs⟩⟩
  obtain ⟨p, q, hp, hq, hb⟩ := attained_extrema (system_compact l u w L U) h
  refine ⟨p, hp, q, hq, ?_⟩
  intro t ht
  by_cases hw : total w = 0
  · obtain ⟨hc, hd⟩ := translate_down hw ht
    exact ⟨(hb _ hc).1.trans (massSum_mono hd), fun hn => (hn hw).elim⟩
  · have he := hb t ((system_iff _ _ _ _ _ t).mpr ⟨ht, response_cap hw ht⟩)
    exact ⟨he.1, fun _ => he.2⟩

theorem joint_sum_iff (l u : Gaps) (w : Weights) (L U m : ℝ) :
    (∃ s, Joint l u w L U s ∧ massSum s = m) ↔
      ∃ p ∈ options l u w L U, ∃ q ∈ options l u w L U,
        massSum p ≤ m ∧ (total w = 0 ∨ m ≤ massSum q) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨p, hp, q, hq, h⟩ := sharp_options ⟨s, hs⟩
    exact ⟨p, hp, q, hq, (h s hs).1, or_iff_not_imp_left.mpr (h s hs).2⟩
  · rintro ⟨p, hp, q, hq, hl, hw | hu⟩
    · exact raise_sum hw (option_fits hp) hl
    · obtain ⟨s, hs, he⟩ := (finite_range_test (system_compact l u w L U) m).mpr
        ⟨p, q, hp, hq, hl, hu⟩
      exact ⟨s, ((system_iff _ _ _ _ _ s).mp hs).1, he⟩

theorem no_upper_bound {l u : Gaps} {w : Weights} {L U : ℝ}
    (hw : total w = 0) (hne : ∃ s, Joint l u w L U s) (M : ℝ) :
    ∃ t, Joint l u w L U t ∧ M < massSum t := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht, he⟩ := raise_sum hw hs (le_max_left _ (M + 1))
  exact ⟨t, ht, he.symm ▸ lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum
