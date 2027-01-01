import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace PhiLadderSeparation

open Constants

noncomputable section

lemma phi_zpow_neg_one : phi ^ (-1 : ℤ) = phi - 1 := by
  have hne : phi ≠ 0 := ne_of_gt phi_pos
  have e1 : phi ^ (-1 : ℤ) = phi⁻¹ := by
    simp only [zpow_neg, zpow_one]
  rw [e1, inv_eq_iff_eq_inv, eq_comm, inv_eq_one_div, div_eq_iff (by
    have := phi_gt_onePointFive; linarith : phi - 1 ≠ 0)]
  nlinarith [phi_sq_eq]

lemma phi_zpow_neg_two : phi ^ (-2 : ℤ) = 2 - phi := by
  have hne : phi ≠ 0 := ne_of_gt phi_pos
  have e2 : phi ^ (-2 : ℤ) = (phi ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  have hsq : phi ^ 2 = phi + 1 := phi_sq_eq
  rw [e2, hsq, inv_eq_iff_eq_inv, eq_comm, inv_eq_one_div, div_eq_iff (by
    have := phi_lt_onePointSixTwo; linarith : 2 - phi ≠ 0)]
  nlinarith [hsq]

theorem phi_zpow_sub_one_abs_ge (t : ℤ) (ht : t ≠ 0) :
    phi ^ (-2 : ℤ) ≤ |phi ^ t - 1| := by
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hlo := phi_gt_onePointFive
  have hhi := phi_lt_onePointSixTwo
  have hi1 := phi_zpow_neg_one
  have hi2 := phi_zpow_neg_two
  rcases lt_or_gt_of_ne ht with hneg | hpos
  ·
    have hle : t ≤ -1 := by omega
    have hmono : phi ^ t ≤ phi ^ (-1 : ℤ) := zpow_le_zpow_right₀ (le_of_lt h1) hle
    rw [hi1] at hmono
    rw [abs_of_nonpos (by linarith), hi2]
    linarith
  ·
    have hge : (1 : ℤ) ≤ t := by omega
    have hmono : phi ^ (1 : ℤ) ≤ phi ^ t := zpow_le_zpow_right₀ (le_of_lt h1) hge
    rw [zpow_one] at hmono
    rw [abs_of_nonneg (by linarith), hi2]
    linarith

theorem phi_zpow_sub_one_abs_eq_at_neg_one :
    |phi ^ (-1 : ℤ) - 1| = phi ^ (-2 : ℤ) := by
  have hhi := phi_lt_onePointSixTwo
  have hi1 := phi_zpow_neg_one
  have hi2 := phi_zpow_neg_two
  rw [hi1, hi2, abs_of_nonpos (by linarith)]
  ring

theorem phi_zpow_absolute_separation (r s : ℤ) (hne : s ≠ r) :
    phi ^ (r - 2) ≤ |phi ^ s - phi ^ r| := by
  have hpos : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have ht : s - r ≠ 0 := by omega
  have hkey := phi_zpow_sub_one_abs_ge (s - r) ht
  have hfactor : phi ^ s - phi ^ r = phi ^ r * (phi ^ (s - r) - 1) := by
    have hsplit : phi ^ r * phi ^ (s - r) = phi ^ s := by
      have hexp : r + (s - r) = s := by omega
      rw [← zpow_add₀ (ne_of_gt phi_pos), hexp]
    rw [← hsplit]; ring
  have hsplit : phi ^ (r - 2) = phi ^ r * phi ^ (-2 : ℤ) := by
    have hexp : r + (-2 : ℤ) = r - 2 := by omega
    rw [← hexp, zpow_add₀ (ne_of_gt phi_pos)]
  rw [hfactor, abs_mul, abs_of_pos hpos, hsplit]
  exact mul_le_mul_of_nonneg_left hkey (le_of_lt hpos)

theorem phi_zpow_absolute_separation_sharp (r : ℤ) :
    |phi ^ (r - 1) - phi ^ r| = phi ^ (r - 2) := by
  have hpos : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have hfactor : phi ^ (r - 1) - phi ^ r
      = phi ^ r * (phi ^ (-1 : ℤ) - 1) := by
    have hsplit : phi ^ r * phi ^ (-1 : ℤ) = phi ^ (r - 1) := by
      have hexp : r + (-1 : ℤ) = r - 1 := by omega
      rw [← hexp, zpow_add₀ (ne_of_gt phi_pos)]
    rw [← hsplit]; ring
  have hsplit : phi ^ (r - 2) = phi ^ r * phi ^ (-2 : ℤ) := by
    have hexp : r + (-2 : ℤ) = r - 2 := by omega
    rw [← hexp, zpow_add₀ (ne_of_gt phi_pos)]
  rw [hfactor, abs_mul, abs_of_pos hpos, hsplit, phi_zpow_sub_one_abs_eq_at_neg_one]

theorem phi_zpow_relative_separation (r s : ℤ) (hne : s ≠ r) :
    phi ^ (-2 : ℤ) ≤ |phi ^ s - phi ^ r| / phi ^ r := by
  have hpos : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  rw [le_div_iff₀ hpos]
  have habs := phi_zpow_absolute_separation r s hne
  have hsplit : phi ^ (r - 2) = phi ^ (-2 : ℤ) * phi ^ r := by
    have hexp : (-2 : ℤ) + r = r - 2 := by omega
    rw [← hexp, zpow_add₀ (ne_of_gt phi_pos)]
  rw [hsplit] at habs
  exact habs

theorem phi_zpow_relative_separation_sharp (r : ℤ) :
    |phi ^ (r - 1) - phi ^ r| / phi ^ r = phi ^ (-2 : ℤ) := by
  have hpos : (0 : ℝ) < phi ^ r := zpow_pos phi_pos _
  have hexp : (r - 2) - r = (-2 : ℤ) := by omega
  rw [phi_zpow_absolute_separation_sharp r, ← zpow_sub₀ (ne_of_gt phi_pos), hexp]

theorem phi_zpow_relative_separation_numeric (r s : ℤ) (hne : s ≠ r) :
    (0.38 : ℝ) ≤ |phi ^ s - phi ^ r| / phi ^ r := by
  have h := phi_zpow_relative_separation r s hne
  have hi2 := phi_zpow_neg_two
  have hhi := phi_lt_onePointSixTwo
  rw [hi2] at h
  linarith

end

end PhiLadderSeparation
end Constants
end RecognitionPhysics.Derivation
