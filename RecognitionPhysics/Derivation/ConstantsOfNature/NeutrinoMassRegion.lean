import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassCandidates
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoIntervalWitnesses

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRegion

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoMassRange NeutrinoMassDifferential NeutrinoMassCandidates NeutrinoIntervalWitnesses

variable {ι : Type}

theorem region_closed (f : Constraints ι) : IsClosed (region f) := by
  have e : region f = (⋂ i, {s : SquaredSpectrum | 0 ≤ s i}) ∩
      (⋂ k, {s : SquaredSpectrum | (f k).2 ≤ (f k).1 s}) := by
    ext s
    simp [region]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun k => isClosed_le continuous_const (f k).1.continuous_of_finiteDimensional)

theorem region_blend {f : Constraints ι} {s t : SquaredSpectrum}
    (hs : s ∈ region f) (ht : t ∈ region f) {r : ℝ} (hl : 0 ≤ r) (hu : r ≤ 1) :
    blend s t r ∈ region f := by
  have hn := sub_nonneg.mpr hu
  refine ⟨fun i => add_nonneg (mul_nonneg hn (hs.1 i)) (mul_nonneg hl (ht.1 i)), ?_⟩
  intro k
  change (f k).2 ≤ (f k).1 ((1 - r) • s + r • t)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hs.2 k) hn,
    mul_le_mul_of_nonneg_left (ht.2 k) hl]

theorem sum_intermediate {s t : SquaredSpectrum} {m : ℝ}
    (hl : massSum s ≤ m) (hu : m ≤ massSum t) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ massSum (blend s t r) = m := by
  have hc : Continuous (fun r => massSum (blend s t r)) :=
    massSum_continuous.comp (show Continuous (blend s t) by unfold blend; fun_prop)
  have h0 : blend s t 0 = s := by ext i; simp [blend]
  have h1 : blend s t 1 = t := by ext i; simp [blend]
  have hit : m ∈ Set.Icc (massSum (blend s t 0)) (massSum (blend s t 1)) := by
    rw [h0, h1]
    exact ⟨hl, hu⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hit
  exact ⟨r, hr.1, hr.2, he⟩

theorem attained_extrema [Finite ι] {f : Constraints ι} (hc : IsCompact (region f))
    (hne : (region f).Nonempty) :
    ∃ p q, Candidate f p ∧ Candidate f q ∧
      ∀ s ∈ region f, massSum p ≤ massSum s ∧ massSum s ≤ massSum q := by
  obtain ⟨p, hp, hl⟩ := hc.exists_isMinOn hne massSum_continuous.continuousOn
  obtain ⟨q, hq, hu⟩ := hc.exists_isMaxOn hne massSum_continuous.continuousOn
  exact ⟨p, q, extrema_are_candidates hp (Or.inl hl), extrema_are_candidates hq (Or.inr hu),
    fun _ hs => ⟨hl hs, hu hs⟩⟩

theorem finite_range_test [Finite ι] {f : Constraints ι} (hc : IsCompact (region f))
    (m : ℝ) :
    (∃ s ∈ region f, massSum s = m) ↔
      ∃ p q, Candidate f p ∧ Candidate f q ∧ massSum p ≤ m ∧ m ≤ massSum q := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨p, q, hp, hq, h⟩ := attained_extrema hc ⟨s, hs⟩
    exact ⟨p, q, hp, hq, h s hs⟩
  · rintro ⟨p, q, hp, hq, hl, hu⟩
    obtain ⟨r, hr, hs, he⟩ := sum_intermediate hl hu
    exact ⟨_, region_blend hp.1 hq.1 hr hs, he⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRegion
