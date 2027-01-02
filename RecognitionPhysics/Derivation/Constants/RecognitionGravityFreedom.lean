import RecognitionPhysics.Derivation.Constants.RecognitionLengthBridge

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

variable {H : Type*} [AddCommGroup H]

/-- The ratios of gravity coefficients are fixed by the cost reading. -/
theorem relative_gravity {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : Preserves L M) (x : H) :
    gravityAt (M x) / gravityAt (M e) = LambdaRecDerivation.J_curv (L x) / b := by
  rw [gravity_factor, gravity_factor, mul_div_mul_right _ _ (ne_of_gt G_pos),
    ← div_pow, relative_squares hb.1 hm, div_pow, balance_sq hb, LambdaRecDerivation.J_curv]
  have hp := balance_pos hb
  field_simp

theorem length_of_gravity {g : ℝ} (hg : 0 < g) :
    gravityAt (Real.sqrt (g / G)) = g := by
  rw [gravity_factor, Real.sq_sqrt (div_pos hg G_pos).le, div_mul_cancel₀ _ (ne_of_gt G_pos)]

/-- Without identifying a native step, the comparisons allow exactly one
additive reading for every proposed positive coefficient. -/
theorem unique_at_gravity {L : H →+ ℝ} {e : H} {b g : ℝ}
    (hb : Balanced b (L e)) (hg : 0 < g) :
    ∃! M : H →+ ℝ, Preserves L M ∧ gravityAt (M e) = g := by
  have hp := Real.sqrt_pos.mpr (div_pos hg G_pos)
  obtain ⟨M, ⟨hm, he⟩, hu⟩ := unique_readout hb.1 hp
  refine ⟨M, ⟨hm, he.symm ▸ length_of_gravity hg⟩, ?_⟩
  rintro N ⟨hn, h⟩
  exact hu N ⟨hn, (gravity_eq_iff (hn e hb.1) hp).mp (h.trans (length_of_gravity hg).symm)⟩

theorem native_gravity_unique {L : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) :
    ∃! M : H →+ ℝ, Preserves L M ∧ gravityAt (M e) = G :=
  unique_at_gravity hb G_pos

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
