import Mathlib
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost

open Real

lemma differentiableAt_Jcost (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ Jcost x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold Jcost
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div_const
    apply DifferentiableAt.add differentiableAt_id
    exact differentiableAt_inv hxne
  · exact differentiableAt_const 1

lemma deriv_Jcost_eq (x : ℝ) (hx : 0 < x) :
    deriv Jcost x = (1 - x⁻¹ ^ 2) / 2 := by
  have hxne : x ≠ 0 := ne_of_gt hx

  have h_inv : HasDerivAt (·⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
  have h_id : HasDerivAt id 1 x := hasDerivAt_id x
  have h_add : HasDerivAt (fun y => y + y⁻¹) (1 + -(x ^ 2)⁻¹) x :=
    h_id.add h_inv
  have h_div : HasDerivAt (fun y => (y + y⁻¹) / 2) ((1 + -(x ^ 2)⁻¹) / 2) x :=
    h_add.div_const 2
  have h_sub : HasDerivAt (fun y => (y + y⁻¹) / 2 - 1) ((1 + -(x ^ 2)⁻¹) / 2) x :=
    h_div.sub_const 1

  have h_eq : (1 + -(x ^ 2)⁻¹) / 2 = (1 - x⁻¹ ^ 2) / 2 := by
    have h1 : (x ^ 2)⁻¹ = x⁻¹ ^ 2 := by
      rw [pow_two, pow_two, mul_inv_rev]
    rw [h1]
    ring
  rw [h_eq] at h_sub
  exact h_sub.deriv

noncomputable def linJ (x L : ℝ) : ℝ := ((x - x⁻¹) / 2) * L

lemma linJ_unit (L : ℝ) : linJ 1 L = 0 := by simp [linJ]

theorem linJ_eq_derivative_times_x (x L : ℝ) (hx : 0 < x) :
    linJ x L = deriv Jcost x * x * L := by
  have hxne : x ≠ 0 := ne_of_gt hx
  rw [deriv_Jcost_eq x hx]
  unfold linJ

  have h_key : (1 - x⁻¹ ^ 2) * x = x - x⁻¹ := by
    have h1 : x⁻¹ ^ 2 * x = x⁻¹ := by
      rw [pow_two]
      calc x⁻¹ * x⁻¹ * x = x⁻¹ * (x⁻¹ * x) := by ring
        _ = x⁻¹ * 1 := by rw [inv_mul_cancel₀ hxne]
        _ = x⁻¹ := by ring
    calc (1 - x⁻¹ ^ 2) * x
        = x - x⁻¹ ^ 2 * x := by ring
      _ = x - x⁻¹ := by rw [h1]
  calc ((x - x⁻¹) / 2) * L
      = (x - x⁻¹) / 2 * L := by ring
    _ = ((1 - x⁻¹ ^ 2) * x) / 2 * L := by rw [h_key]
    _ = (1 - x⁻¹ ^ 2) / 2 * x * L := by ring

noncomputable def remJ (x L : ℝ) : ℝ :=
  Jcost (x * exp L) - Jcost x - linJ x L

lemma remJ_eq_exp_remainders (x L : ℝ) :
    remJ x L =
      x / 2 * (exp L - 1 - L) +
        x⁻¹ / 2 * (exp (-L) - 1 + L) := by
  have hinv : (x * exp L)⁻¹ = x⁻¹ * exp (-L) := by
    rw [mul_inv_rev, Real.exp_neg]
    ring
  unfold remJ linJ Jcost
  rw [hinv]
  ring

lemma exp_remainder_nonneg (L : ℝ) : 0 ≤ exp L - 1 - L := by
  linarith [Real.add_one_le_exp L]

lemma exp_neg_remainder_nonneg (L : ℝ) : 0 ≤ exp (-L) - 1 + L := by
  linarith [Real.add_one_le_exp (-L)]

lemma remJ_nonneg (x L : ℝ) (hx : 0 < x) : 0 ≤ remJ x L := by
  rw [remJ_eq_exp_remainders x L]
  apply add_nonneg
  · exact mul_nonneg (div_nonneg hx.le (by norm_num)) (exp_remainder_nonneg L)
  · exact mul_nonneg (div_nonneg (inv_pos.mpr hx).le (by norm_num))
      (exp_neg_remainder_nonneg L)

lemma remJ_le_quadratic (x L : ℝ) (hx : 0 < x) (hL : |L| ≤ 1) :
    remJ x L ≤ ((x + x⁻¹) / 2) * L ^ 2 := by
  have h₁ : exp L - 1 - L ≤ L ^ 2 := by
    calc
      exp L - 1 - L = |exp L - 1 - L| :=
        (abs_of_nonneg (exp_remainder_nonneg L)).symm
      _ ≤ L ^ 2 := Real.abs_exp_sub_one_sub_id_le hL
  have h₂ : exp (-L) - 1 + L ≤ L ^ 2 := by
    calc
      exp (-L) - 1 + L = |exp (-L) - 1 + L| :=
        (abs_of_nonneg (exp_neg_remainder_nonneg L)).symm
      _ = |exp (-L) - 1 - (-L)| := by congr 1; ring
      _ ≤ (-L) ^ 2 := Real.abs_exp_sub_one_sub_id_le (by simpa [abs_neg] using hL)
      _ = L ^ 2 := by ring
  rw [remJ_eq_exp_remainders x L]
  calc
    x / 2 * (exp L - 1 - L) + x⁻¹ / 2 * (exp (-L) - 1 + L)
        ≤ x / 2 * L ^ 2 + x⁻¹ / 2 * L ^ 2 := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left h₁ (div_nonneg hx.le (by norm_num)))
            (mul_le_mul_of_nonneg_left h₂
              (div_nonneg (inv_pos.mpr hx).le (by norm_num)))
    _ = ((x + x⁻¹) / 2) * L ^ 2 := by ring

lemma remJ_abs_le_quadratic (x L : ℝ) (hx : 0 < x) (hL : |L| ≤ 1) :
    |remJ x L| ≤ ((x + x⁻¹) / 2) * L ^ 2 := by
  rw [abs_of_nonneg (remJ_nonneg x L hx)]
  exact remJ_le_quadratic x L hx hL

theorem remJ_quadratic_bound (x : ℝ) (hx : 0 < x) :
    ∃ C > 0, ∀ L, |L| ≤ 1 → |remJ x L| ≤ C * L ^ 2 := by
  refine ⟨(x + x⁻¹) / 2, ?_, ?_⟩
  · positivity
  · intro L hL
    exact remJ_abs_le_quadratic x L hx hL

lemma remJ_unit (L : ℝ) : remJ 1 L = Jcost (exp L) := by
  unfold remJ linJ Jcost
  simp

lemma Jcost_exp_nonneg (L : ℝ) : 0 ≤ Jcost (exp L) :=
  Jcost_nonneg (exp_pos L)

theorem linJ_matches_harm_def (x L : ℝ) :
    linJ x L = ((x - x⁻¹) / 2) * L := rfl

theorem harm_linearization_correct (x L : ℝ) (hx : 0 < x) :

    linJ x L = deriv Jcost x * x * L :=
  linJ_eq_derivative_times_x x L hx

end Cost
end RecognitionPhysics.Derivation
