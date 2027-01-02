import RecognitionPhysics.Derivation.Constants.MassAssignmentBounds

namespace RecognitionPhysics.Derivation.Constants.MassAssignmentCommon

noncomputable section

open MassShape MassTargetCeiling MassAssignment MassAssignmentBounds

/-- With a common relative tolerance, the fixed assignment has a cubic threshold. -/
def margin (t : ℝ) := (1 + t) ^ 3 - fixedRatio * (1 - t)

theorem increasing {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : margin u < margin v := by
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + u by linarith)
    (show 1 + u ≤ 1 + v by linarith) 3
  unfold margin
  linarith [mul_lt_mul_of_pos_left huv fixed_pos]

theorem signs : margin (1 - 5.68e-45) < 0 ∧ 0 < margin (1 - 5.63e-45) := by
  unfold margin
  constructor <;> linarith [ratio_bounds.1, ratio_bounds.2]

theorem common_iff (t : ℝ) : Fixed t t ↔ 0 ≤ t ∧ 0 ≤ margin t := by
  rw [fixed_iff]
  constructor
  · rintro ⟨ht, he, hc⟩
    obtain ⟨hp, i, j, hf⟩ := attains he
    have hs := pow_le_pow_left₀ hp.le (band_iff.mp hf.1).2 2
    refine ⟨ht, ?_⟩
    unfold margin
    linarith [mul_le_mul_of_nonneg_left hs ht]
  · rintro ⟨ht, hm⟩
    have hh : 1 - 5.68e-45 ≤ t := by
      by_contra! h
      linarith [increasing ht h, signs.1]
    rw [cap, if_neg (show ¬t < switch by linarith [switch_bounds.2])]
    unfold margin at hm
    exact ⟨ht, by linarith [numeric.2.2], by linarith⟩

theorem fixed_threshold :
    ∃ r : ℝ, 1 - 5.68e-45 < r ∧ r < 1 - 5.63e-45 ∧
      (1 + r) ^ 3 = fixedRatio * (1 - r) ∧ (∀ t : ℝ, Fixed t t ↔ r ≤ t) := by
  have hcont : Continuous margin := by unfold margin; fun_prop
  obtain ⟨r, ⟨hl, hu⟩, hr⟩ := intermediate_value_Icc
    (show (1 : ℝ) - 5.68e-45 ≤ 1 - 5.63e-45 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨signs.1.le, signs.2.le⟩)
  have hp : 0 ≤ r := by linarith
  refine ⟨r, hl.lt_of_ne ?_, hu.lt_of_ne ?_, sub_eq_zero.mp hr, ?_⟩
  · intro he
    rw [← he] at hr
    exact signs.1.ne hr
  · intro he
    rw [he] at hr
    exact signs.2.ne hr.symm
  intro t
  rw [common_iff]
  constructor
  · rintro ⟨ht, hm⟩
    by_contra! h
    linarith [increasing ht h]
  · intro ht
    exact ⟨hp.trans ht, ht.eq_or_lt.elim (fun h => h ▸ hr.ge)
      (fun h => by linarith [increasing hp h])⟩

end

end RecognitionPhysics.Derivation.Constants.MassAssignmentCommon
