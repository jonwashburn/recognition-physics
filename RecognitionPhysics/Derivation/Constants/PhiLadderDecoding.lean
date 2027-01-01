import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.PhiLadderSeparation

namespace RecognitionPhysics.Derivation
namespace Constants
namespace PhiLadderDecoding

open Constants
open Constants.PhiLadderSeparation

noncomputable section

noncomputable def residual (x : ℝ) (r : ℤ) : ℝ := |x - phi ^ r| / phi ^ r

def DecodesTo (rho x : ℝ) (r : ℤ) : Prop := residual x r < rho

noncomputable def decodingRadius : ℝ := phi ^ (-3 : ℤ)

lemma phi_zpow_neg_three : phi ^ (-3 : ℤ) = (phi - 1) / phi ^ 2 := by
  have hne : phi ≠ 0 := ne_of_gt phi_pos
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  have hsq_ne : (phi : ℝ) ^ 2 ≠ 0 := by positivity
  have e3 : phi ^ (-3 : ℤ) = (phi ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hcube : phi ^ (3 : ℕ) = 2 * phi + 1 := by
    have : phi ^ (3 : ℕ) = phi * phi ^ 2 := by ring
    rw [this, hsq]; nlinarith [hsq]
  have hcube_pos : (0 : ℝ) < 2 * phi + 1 := by nlinarith [phi_pos]
  rw [e3, hcube, hsq]
  rw [eq_div_iff (by nlinarith [phi_gt_onePointFive] : (phi : ℝ) + 1 ≠ 0)]
  field_simp
  nlinarith [hsq]

lemma decodingRadius_pos : 0 < decodingRadius := by
  unfold decodingRadius; exact zpow_pos phi_pos _

lemma decodingRadius_lt_one : decodingRadius < 1 := by
  unfold decodingRadius
  rw [phi_zpow_neg_three]
  have h1 := phi_gt_onePointFive
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  rw [div_lt_one (by nlinarith : (0 : ℝ) < phi ^ 2)]
  nlinarith

lemma decodingRadius_mul_sq : decodingRadius * phi ^ 2 = phi - 1 := by
  unfold decodingRadius
  rw [phi_zpow_neg_three]
  have hphi : (phi : ℝ) ≠ 0 := ne_of_gt phi_pos
  have hne : (phi : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ hphi
  field_simp

theorem decodingRadius_balance :
    (1 - decodingRadius) * phi = 1 + decodingRadius := by
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  have hkey : decodingRadius * (phi + 1) = phi - 1 := by
    rw [← hsq]; exact decodingRadius_mul_sq
  linear_combination -hkey

lemma bracket_of_decodes {rho x : ℝ} {r : ℤ} (h : DecodesTo rho x r) :
    (1 - rho) * phi ^ r < x ∧ x < (1 + rho) * phi ^ r := by
  have hpos : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have h' : |x - phi ^ r| < rho * phi ^ r := by
    have := h
    unfold DecodesTo residual at this
    rwa [div_lt_iff₀ hpos] at this
  have habs := abs_lt.mp h'
  constructor <;> nlinarith [habs.1, habs.2]

theorem rung_decode_unique {x : ℝ} {r s : ℤ}
    (hr : DecodesTo decodingRadius x r) (hs : DecodesTo decodingRadius x s) :
    r = s := by
  by_contra hne

  wlog hlt : r < s generalizing r s
  · exact this hs hr (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hone : (1 : ℝ) < phi := one_lt_phi
  have hrp : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have hstep : phi ^ (r + 1) ≤ phi ^ s :=
    zpow_le_zpow_right₀ (le_of_lt hone) (by omega)
  have hsucc : phi ^ (r + 1) = phi ^ r * phi := by
    rw [zpow_add₀ (ne_of_gt phi_pos), zpow_one]
  have hupper := (bracket_of_decodes hr).2
  have hlower := (bracket_of_decodes hs).1
  have hrad_lt : decodingRadius < 1 := decodingRadius_lt_one
  have hchain : (1 - decodingRadius) * phi ^ (r + 1) ≤ (1 - decodingRadius) * phi ^ s :=
    mul_le_mul_of_nonneg_left hstep (by linarith)
  have hbal := decodingRadius_balance

  have : (1 + decodingRadius) * phi ^ r ≤ (1 - decodingRadius) * phi ^ (r + 1) := by
    rw [hsucc]
    nlinarith [hrp, hbal]
  linarith [hupper, hlower, hchain, this]

theorem decodingRadius_sharp (r : ℤ) :
    residual ((1 + decodingRadius) * phi ^ r) r = decodingRadius ∧
      residual ((1 + decodingRadius) * phi ^ r) (r + 1) = decodingRadius := by
  have hrp : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have hrad_pos := decodingRadius_pos
  have hrad_lt := decodingRadius_lt_one
  have hsucc : phi ^ (r + 1) = phi ^ r * phi := by
    rw [zpow_add₀ (ne_of_gt phi_pos), zpow_one]
  have hbal := decodingRadius_balance
  constructor
  · unfold residual
    have hdiff : (1 + decodingRadius) * phi ^ r - phi ^ r = decodingRadius * phi ^ r := by
      ring
    rw [hdiff, abs_of_nonneg (by positivity), mul_div_assoc,
      div_self (ne_of_gt hrp), mul_one]
  · unfold residual
    rw [hsucc]
    have hprod_pos : (0 : ℝ) < phi ^ r * phi := mul_pos hrp phi_pos
    have hnonneg : (0 : ℝ) ≤ decodingRadius * (phi ^ r * phi) :=
      le_of_lt (mul_pos hrad_pos hprod_pos)
    have hdiff : (1 + decodingRadius) * phi ^ r - phi ^ r * phi
        = -(decodingRadius * (phi ^ r * phi)) := by
      nlinarith [hbal, hrp]
    rw [hdiff, abs_neg, abs_of_nonneg hnonneg, mul_div_assoc,
      div_self (ne_of_gt hprod_pos), mul_one]

theorem decodingRadius_gt_half_min_distance :
    phi ^ (-2 : ℤ) / 2 < decodingRadius := by
  unfold decodingRadius
  rw [phi_zpow_neg_two, phi_zpow_neg_three]
  have h1 := phi_gt_onePointFive
  have h2 := phi_lt_onePointSixTwo
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  rw [div_lt_div_iff₀ (by norm_num) (by nlinarith : (0 : ℝ) < phi ^ 2)]
  nlinarith

theorem decodingRadius_gt_point_two_three : (0.23 : ℝ) < decodingRadius := by
  unfold decodingRadius
  rw [phi_zpow_neg_three]
  have h1 := phi_gt_onePointFive
  have h2 := phi_lt_onePointSixTwo
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  rw [lt_div_iff₀ (by nlinarith : (0 : ℝ) < phi ^ 2)]
  nlinarith

theorem rung_excluded_of_decodes_elsewhere {x : ℝ} {r s : ℤ}
    (hs : DecodesTo decodingRadius x s) (hne : r ≠ s) :
    ¬ DecodesTo decodingRadius x r := by
  intro hr
  exact hne (rung_decode_unique hr hs)

end

end PhiLadderDecoding
end Constants
end RecognitionPhysics.Derivation
