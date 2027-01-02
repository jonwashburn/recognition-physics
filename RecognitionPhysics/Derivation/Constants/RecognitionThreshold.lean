import RecognitionPhysics.Derivation.Constants.RecognitionLengthBridge

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open LambdaRecDerivation

variable {H : Type*} [AddCommGroup H]

/-- Only a binary comparison on the positive branch. Neither the balanced
value nor equality of residual magnitudes is required of the second reading. -/
def ThresholdAgreement (b : ℝ) (L M : H →+ ℝ) : Prop :=
  ∀ x, (0 < L x ∧ b < J_curv (L x)) ↔
    (0 < M x ∧ 0 < LambdaRecDerivation.K (M x))

theorem cost_above_iff {b u : ℝ} (hb : Balanced b u) (v : ℝ) :
    (0 < v ∧ b < J_curv v) ↔ u < v := by
  have h := hb.2
  have hu := hb.1
  rw [J_curv] at h
  rw [J_curv]
  constructor
  · rintro ⟨hv, he⟩
    nlinarith
  · intro hlt
    exact ⟨lt_trans hu hlt, by nlinarith⟩

theorem native_above_iff (w : ℝ) :
    (0 < w ∧ 0 < LambdaRecDerivation.K w) ↔ 1 < w := by
  rw [LambdaRecDerivation.K, lambda_rec, ell0, one_pow, div_one]
  constructor
  · rintro ⟨hw, he⟩
    nlinarith
  · intro hw
    exact ⟨by linarith, by nlinarith⟩

theorem threshold_iff {L M : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    ThresholdAgreement b L M ↔ ∀ x, L e < L x ↔ 1 < M x := by
  simp only [ThresholdAgreement, cost_above_iff hb, native_above_iff]

/-- Repeated copies of any positive increment eventually cross the threshold.
Thus even preservation of signs follows from the binary observations. -/
theorem threshold_preserves {L M : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e))
    (ht : ThresholdAgreement b L M) : Preserves L M := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (L e / L x)
  have h : 1 < M (n • x) := by
    apply ((threshold_iff hb).mp ht _).mp
    rw [map_nsmul, nsmul_eq_mul]
    exact (div_lt_iff₀ hx).mp hn
  rw [map_nsmul, nsmul_eq_mul] at h
  by_contra! hc
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hc))
    (lt_trans zero_lt_one h)

theorem native_threshold {L M : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e))
    (hm : Preserves L M) (hs : SameStep M e) : ThresholdAgreement b L M := by
  apply (threshold_iff hb).mpr
  intro x
  have h := ((balance_iff _ _).mp hb).2
  rw [(native_reading_iff hb hm).mp hs, ← h, lt_div_iff₀ hb.1, one_mul]

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
