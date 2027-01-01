import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.GapWeight

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaExponentialForm

open Real Constants

noncomputable section

theorem alphaInv_def : alphaInv = alpha_seed * Real.exp (-(f_gap / alpha_seed)) := rfl

theorem alpha_seed_positive : 0 < alpha_seed := by
  unfold alpha_seed
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

theorem alphaInv_positive : 0 < alphaInv := by
  unfold alphaInv
  exact mul_pos alpha_seed_positive (Real.exp_pos _)

theorem exp_factor_bounded (hfg : 0 ≤ f_gap) :
    0 < Real.exp (-(f_gap / alpha_seed)) ∧ Real.exp (-(f_gap / alpha_seed)) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    apply neg_nonpos_of_nonneg
    exact div_nonneg hfg (le_of_lt alpha_seed_positive)

theorem alphaInv_seed_ratio :
    alphaInv / alpha_seed = Real.exp (-(f_gap / alpha_seed)) := by
  unfold alphaInv
  field_simp

theorem log_alphaInv_seed_ratio :
    Real.log (alphaInv / alpha_seed) = -(f_gap / alpha_seed) := by
  rw [alphaInv_seed_ratio]
  exact Real.log_exp _

theorem log_alphaInv_eq :
    Real.log alphaInv = Real.log alpha_seed - f_gap / alpha_seed := by
  have h := log_alphaInv_seed_ratio
  rw [Real.log_div (ne_of_gt alphaInv_positive) (ne_of_gt alpha_seed_positive)] at h
  linarith

noncomputable def alphaInv_of_gap (g : ℝ) : ℝ := alpha_seed * Real.exp (-(g / alpha_seed))

theorem alphaInv_of_gap_at_canonical : alphaInv_of_gap f_gap = alphaInv := rfl

theorem deriv_alphaInv_of_gap (g : ℝ) :
    deriv alphaInv_of_gap g = -(alphaInv_of_gap g / alpha_seed) := by
  unfold alphaInv_of_gap

  have h_id : HasDerivAt (fun g : ℝ => g) 1 g := hasDerivAt_id g
  have h_div : HasDerivAt (fun g : ℝ => g / alpha_seed) (1 / alpha_seed) g :=
    h_id.div_const alpha_seed
  have h1 : HasDerivAt (fun g : ℝ => -(g / alpha_seed)) (-(1 / alpha_seed)) g :=
    h_div.neg

  have h2 : HasDerivAt (fun g : ℝ => Real.exp (-(g / alpha_seed)))
      (Real.exp (-(g / alpha_seed)) * (-(1 / alpha_seed))) g :=
    (Real.hasDerivAt_exp _).comp g h1

  have h3 : HasDerivAt (fun g : ℝ => alpha_seed * Real.exp (-(g / alpha_seed)))
      (alpha_seed * (Real.exp (-(g / alpha_seed)) * (-(1 / alpha_seed)))) g :=
    h2.const_mul alpha_seed

  have heq : alpha_seed * (Real.exp (-(g / alpha_seed)) * (-(1 / alpha_seed)))
       = -(alpha_seed * Real.exp (-(g / alpha_seed)) / alpha_seed) := by
    field_simp
  rw [← heq]
  exact h3.deriv

theorem logarithmic_derivative_constant (g : ℝ) :
    deriv (fun g => Real.log (alphaInv_of_gap g)) g = -(1 / alpha_seed) := by
  have hpos : 0 < alphaInv_of_gap g := by
    unfold alphaInv_of_gap
    exact mul_pos alpha_seed_positive (Real.exp_pos _)
  have h_log_eq : ∀ g, Real.log (alphaInv_of_gap g) =
      Real.log alpha_seed + (-(g / alpha_seed)) := by
    intro g
    unfold alphaInv_of_gap
    rw [Real.log_mul (ne_of_gt alpha_seed_positive) (ne_of_gt (Real.exp_pos _)), Real.log_exp]

  have h_fun_eq : (fun g => Real.log (alphaInv_of_gap g)) =
      (fun g => Real.log alpha_seed + (-(g / alpha_seed))) := by
    funext g
    exact h_log_eq g
  rw [h_fun_eq]
  have h_const_derivable : HasDerivAt (fun _ : ℝ => Real.log alpha_seed) 0 g :=
    hasDerivAt_const g _
  have h_lin_derivable : HasDerivAt (fun g => -(g / alpha_seed)) (-(1 / alpha_seed)) g := by
    have h1 : HasDerivAt (fun g : ℝ => g) 1 g := hasDerivAt_id g
    have h2 : HasDerivAt (fun g : ℝ => g / alpha_seed) (1 / alpha_seed) g :=
      h1.div_const alpha_seed
    exact h2.neg
  have : HasDerivAt (fun g => Real.log alpha_seed + (-(g / alpha_seed))) (0 + -(1 / alpha_seed)) g :=
    h_const_derivable.add h_lin_derivable
  rw [zero_add] at this
  exact this.deriv

theorem alphaInv_linear_term :
    alphaInv_of_gap 0 = alpha_seed := by
  unfold alphaInv_of_gap
  simp [Real.exp_zero]

theorem alphaInv_linear_rate :
    deriv alphaInv_of_gap 0 = -1 := by
  rw [deriv_alphaInv_of_gap]
  rw [alphaInv_linear_term]
  field_simp

def exponential_form_from_constant_log_derivative : Prop :=
  ∀ (g : ℝ → ℝ),
    (g 0 = alpha_seed) →
    (∀ x, 0 < g x) →
    ContDiff ℝ ⊤ g →
    (∀ x, deriv (fun y => Real.log (g y)) x = -(1 / alpha_seed)) →
    ∀ x, g x = alpha_seed * Real.exp (-(x / alpha_seed))

end

end AlphaExponentialForm
end Constants
end RecognitionPhysics.Derivation
