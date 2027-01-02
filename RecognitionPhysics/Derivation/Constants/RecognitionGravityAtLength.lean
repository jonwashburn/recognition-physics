import RecognitionPhysics.Derivation.Constants.RecognitionCostRoots

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open LambdaRecDerivation PlanckScaleMatching

/-- Evaluate the native formula at a proposed length. The native speed,
action and bit normalization remain fixed. This changes only the length input. -/
def gravityAt (w : ℝ) : ℝ := w ^ 2 * c ^ 3 / (bitNorm * hbar)

theorem native_gravity : gravityAt lambda_rec = G :=
  G_derivation_chain_complete.step5_G_formula.symm

theorem gravity_factor (w : ℝ) : gravityAt w = w ^ 2 * G := by
  rw [gravityAt, G_eq_bitNorm_form, lambda_rec, ell0, one_pow]
  ring

theorem gravity_pos {w : ℝ} (hw : 0 < w) : 0 < gravityAt w := by
  rw [gravity_factor]
  exact mul_pos (pow_pos hw 2) G_pos

theorem gravity_eq_iff {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    gravityAt w = gravityAt v ↔ w = v := by
  rw [gravity_factor, gravity_factor, mul_left_inj' G_pos.ne', sq_eq_sq₀ hw.le hv.le]

theorem gravity_native_iff {w : ℝ} (hw : 0 < w) :
    gravityAt w = G ↔ w = lambda_rec := by
  rw [← native_gravity, gravity_eq_iff hw lambda_rec_pos]

theorem gravity_K_iff {w : ℝ} (hw : 0 < w) :
    gravityAt w = G ↔ LambdaRecDerivation.K w = 0 :=
  (gravity_native_iff hw).trans (lambda_rec_unique_root w hw).symm

theorem matching_length : lambda_rec_SI = lambda_rec := by
  rw [lambda_rec_SI, planck_gate_identity, mul_div_cancel_left₀ _ (pow_ne_zero 3 c_pos.ne'),
    Real.sqrt_sq lambda_rec_pos.le]

theorem planck_ratio_iff {w : ℝ} (hw : 0 < w) :
    gravityAt w = G ↔ w / ell_P = 2 * Real.sqrt (Real.log 2) := by
  rw [gravity_native_iff hw, ← lambda_rec_over_ell_P, matching_length, div_left_inj' ell_P_pos.ne']

theorem gravity_at_balance {b u : ℝ} (h : Balanced b u) :
    gravityAt u = b / 2 * G := by
  rw [gravity_factor, balance_sq h]

/-- Substituting the unconverted length preserves the native coefficient
exactly at the bit cost two. -/
theorem literal_iff {b u : ℝ} (h : Balanced b u) :
    gravityAt u = G ↔ b = 2 := by
  rw [gravity_at_balance h, mul_eq_right₀ G_pos.ne']
  constructor <;> intro he <;> linarith

theorem literal_values :
    gravityAt lambda_0 = G / 2 ∧
    gravityAt lambda_rec_from_Jbit = J_bit_val / 2 * G ∧
    gravityAt lambda_rec_from_Jbit < gravityAt lambda_0 ∧ gravityAt lambda_0 < G := by
  rw [gravity_at_balance normalized_balance, gravity_at_balance golden_balance,
    J_bit_normalized]
  have hp := G_pos
  have hb := J_bit_bounds.2
  refine ⟨by ring, rfl, ?_, ?_⟩ <;> nlinarith

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
