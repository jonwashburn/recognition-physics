import RecognitionPhysics.Derivation.Constants.RecognitionThresholdCalibration

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open LambdaRecDerivation

/-- An integer count in units of the normalized balance length. -/
def integerLength : ℤ →+ ℝ where
  toFun n := (n : ℝ) * lambda_0
  map_zero' := by simp
  map_add' := by intro a b; rw [Int.cast_add, add_mul]

theorem integer_balance : Balanced J_bit_normalized (integerLength 1) := by
  change Balanced _ ((↑(1 : ℤ) : ℝ) * lambda_0)
  simpa only [Int.cast_one, one_mul] using normalized_balance

theorem integer_min (z : ℤ) (hz : 0 < integerLength z) :
    integerLength 1 ≤ integerLength z := by
  change 0 < (z : ℝ) * lambda_0 at hz
  have h : 0 < (z : ℝ) := pos_of_mul_pos_left hz lambda_0_pos.le
  have h1 : (1 : ℤ) ≤ z := Int.add_one_le_of_lt (by exact_mod_cast h : (0 : ℤ) < z)
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr h1) lambda_0_pos.le

theorem integer_readout_iff (w : ℝ) :
    (∃ M, ThresholdAgreement J_bit_normalized integerLength M ∧ M 1 = w) ↔
      1/2 < w ∧ w ≤ 1 := by
  have he := integer_balance.1
  constructor
  · rintro ⟨M,hm,rfl⟩
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := (cuts_classify integer_balance).mp hm
    have hu := (discrete_cut he integer_min t).mp ht
    have hp := lt_of_lt_of_le he hu.1
    change 1/2 < integerLength 1 / t ∧ integerLength 1 / t ≤ 1
    rw [lt_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rintro ⟨hw,hu⟩
    have hp : 0 < w := by linarith
    have ht := div_pos he hp
    refine ⟨byCut integerLength (integerLength 1 / w), ?_, ?_⟩
    · rw [cut_iff integer_balance ht, discrete_cut he integer_min, le_div_iff₀ hp, div_lt_iff₀ hp]
      exact ⟨mul_le_of_le_one_right he.le hu, by nlinarith⟩
    · change integerLength 1 / (integerLength 1 / w) = w
      field_simp

theorem integer_gravity_iff (g : ℝ) :
    (∃ M, ThresholdAgreement J_bit_normalized integerLength M ∧ gravityAt (M 1) = g) ↔
      G / 4 < g ∧ g ≤ G := by
  have hp := G_pos
  constructor
  · rintro ⟨M,hm,rfl⟩
    obtain ⟨h1,h2⟩ := (integer_readout_iff _).mp ⟨M,hm,rfl⟩
    rw [gravity_factor]
    have hl : 1 / 4 < M 1 ^ 2 := by nlinarith
    have hu : M 1 ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith [mul_lt_mul_of_pos_right hl hp], mul_le_of_le_one_left hp.le hu⟩
  · rintro ⟨h1,h2⟩
    have hg : 0 < g := by linarith
    have h : 1 / 2 < Real.sqrt (g / G) ∧ Real.sqrt (g / G) ≤ 1 := by
      rw [Real.lt_sqrt (by norm_num), Real.sqrt_le_iff, lt_div_iff₀ hp, div_le_iff₀ hp]
      exact ⟨by linarith, by norm_num, by linarith⟩
    obtain ⟨M,hm,he⟩ := (integer_readout_iff _).mpr h
    exact ⟨M, hm, by rw [he, length_of_gravity hg]⟩

/-- On the entire real line the same binary test fixes the reading globally. -/
theorem real_reading_iff (M : ℝ →+ ℝ) :
    ThresholdAgreement J_bit_normalized (AddMonoidHom.id ℝ) M ↔
      ∀ x : ℝ, M x = Real.sqrt 2 * x := by
  have hb : Balanced J_bit_normalized (AddMonoidHom.id ℝ lambda_0) := normalized_balance
  have hf : Fine (AddMonoidHom.id ℝ) := by
    intro ε hε
    exact ⟨ε/2, by change 0 < ε/2; linarith, by change ε/2 < ε; linarith⟩
  have h0 := ((balance_iff _ _).mp normalized_balance).2
  have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  constructor
  · intro hm x
    have h := (native_reading_iff hb (threshold_preserves hb hm)).mp
      ((step_forced_iff hb).mpr hf M hm) x
    rw [h, ← h0, lambda_0, AddMonoidHom.id_apply]
    field_simp
  · intro h
    have hm : Preserves (AddMonoidHom.id ℝ) M := by
      intro x hx
      rw [h]
      exact mul_pos hs hx
    apply native_threshold hb hm
    rw [SameStep, h, lambda_0, lambda_rec, ell0]
    field_simp

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
