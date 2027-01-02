import RecognitionPhysics.Derivation.Constants.RecognitionGravityAtLength
import RecognitionPhysics.Derivation.Constants.RecognitionLengthReadings

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open LambdaRecDerivation RecognitionPhysics.Foundation.GoldenScaling

variable {H : Type*} [AddCommGroup H]

/-- Physical identification to be supplied. The balanced element is the very
step whose native length is used in the gravitational coefficient. -/
def SameStep (M : H →+ ℝ) (e : H) : Prop := M e = lambda_rec

/-- The matching native reading is unique on the whole group. -/
theorem unique_native {L : H →+ ℝ} {e : H} {b : ℝ} (hb : Balanced b (L e)) :
    ∃! M : H →+ ℝ, Preserves L M ∧ SameStep M e :=
  unique_readout hb.1 lambda_rec_pos

theorem native_reading_iff {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : Preserves L M) :
    SameStep M e ↔ ∀ x : H, M x = L x / costLength b := by
  have hu := ((balance_iff b (L e)).mp hb).2
  constructor
  · intro hs x
    rw [scalar_of_positive L M e hb.1 hm x, show M e = lambda_rec from hs,
      hu, lambda_rec, ell0, one_div, inv_mul_eq_div]
  · intro h
    rw [SameStep, h, ← hu, div_self (ne_of_gt hb.1), lambda_rec, ell0]

theorem gravity_bridge_iff {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : Preserves L M) :
    gravityAt (M e) = G ↔ SameStep M e :=
  gravity_native_iff (hm e hb.1)

/-- With the normalized length fixed, equality of the two dimensionless
residuals everywhere is equivalent to identifying the balanced step. -/
theorem residuals_iff {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (hm : Preserves L M) :
    SameStep M e ↔
      ∀ x, LambdaRecDerivation.K (M x) = (J_curv (L x) - b) / b := by
  constructor
  · intro hs x
    have hu := ((balance_iff b (L e)).mp hb).2
    rw [LambdaRecDerivation.K, (native_reading_iff hb hm).mp hs, ← hu, div_pow,
      balance_sq hb, lambda_rec, ell0, one_pow, div_one, J_curv]
    have hbp := balance_pos hb
    field_simp
  · intro h
    apply (lambda_rec_unique_root _ (hm e hb.1)).mp
    rw [h, hb.2, sub_self, zero_div]

theorem normalized_residuals_iff {L M : H →+ ℝ} {e : H}
    (he : L e = lambda_0) (hm : Preserves L M) :
    gravityAt (M e) = G ↔
      ∀ x, LambdaRecDerivation.K (M x) = balanceResidual (L x) := by
  have hb : Balanced J_bit_normalized (L e) := he.symm ▸ normalized_balance
  rw [gravity_bridge_iff hb hm, residuals_iff hb hm]
  simp only [balanceResidual, J_bit_normalized, div_one]

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
