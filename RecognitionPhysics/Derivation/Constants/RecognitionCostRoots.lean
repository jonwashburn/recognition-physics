import RecognitionPhysics.Derivation.Constants.LambdaRecDerivation
import RecognitionPhysics.Derivation.Constants.PlanckScaleMatching

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

noncomputable section

open LambdaRecDerivation

/-- A positive length at which the specified curvature cost equals the bit cost. -/
def Balanced (b u : ℝ) : Prop := 0 < u ∧ J_curv u = b

def costLength (b : ℝ) : ℝ := Real.sqrt (b / 2)

theorem balance_sq {b u : ℝ} (h : Balanced b u) : u ^ 2 = b / 2 := by
  have he := h.2
  rw [J_curv] at he
  linarith

theorem balance_pos {b u : ℝ} (h : Balanced b u) : 0 < b :=
  h.2 ▸ (show 0 < J_curv u from mul_pos (by norm_num) (pow_pos h.1 _))

theorem balance_iff (b u : ℝ) :
    Balanced b u ↔ 0 < b ∧ u = costLength b := by
  constructor
  · intro h
    refine ⟨balance_pos h, ?_⟩
    rw [costLength, ← balance_sq h, Real.sqrt_sq h.1.le]
  · rintro ⟨hb, rfl⟩
    have h : 0 < b / 2 := by positivity
    refine ⟨Real.sqrt_pos.mpr h, ?_⟩
    rw [J_curv, costLength, Real.sq_sqrt h.le]
    ring

theorem normalized_balance : Balanced J_bit_normalized lambda_0 := by
  exact ⟨lambda_0_pos, sub_eq_zero.mp balance_at_lambda_0⟩

theorem golden_balance :
    Balanced PlanckScaleMatching.J_bit_val PlanckScaleMatching.lambda_rec_from_Jbit :=
  ⟨PlanckScaleMatching.lambda_rec_from_Jbit_pos, PlanckScaleMatching.extremum_condition⟩

theorem ordered_lengths :
    PlanckScaleMatching.lambda_rec_from_Jbit < lambda_0 ∧ lambda_0 < lambda_rec := by
  have h1 := balance_sq golden_balance
  have h2 := lambda_0_sq
  have h3 := PlanckScaleMatching.J_bit_bounds.2
  have h4 := lambda_0_pos
  have h5 := PlanckScaleMatching.lambda_rec_from_Jbit_pos
  rw [lambda_rec, ell0]
  constructor <;> nlinarith

theorem total_strict : StrictMonoOn totalCost (Set.Ici 0) := by
  intro x hx y _ hxy
  change (0 : ℝ) ≤ x at hx
  unfold totalCost J_curv
  nlinarith

theorem no_positive_minimum (u : ℝ) (hu : 0 < u) :
    ∃ v : ℝ, 0 < v ∧ totalCost v < totalCost u := by
  have hv : 0 < u / 2 := by positivity
  exact ⟨u / 2, hv, total_strict hv.le hu.le (by linarith)⟩

theorem balance_is_not_minimum :
    totalCost lambda_0 = 2 ∧ totalCost (lambda_0 / 2) = 5 / 4 ∧ 0 < lambda_0 / 2 := by
  have hp := lambda_0_pos
  simp only [totalCost, J_bit_normalized, J_curv, div_pow, lambda_0_sq]
  exact ⟨by norm_num, by norm_num, by positivity⟩

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
