import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Constants
namespace PlanckScaleMatching

open Real
open Cost
open Constants

noncomputable def J (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

theorem J_eq_Jcost (x : ℝ) : J x = Jcost x := rfl

theorem J_exp_eq_cosh (t : ℝ) : J (exp t) = cosh t - 1 := by
  unfold J
  have h : (exp t)⁻¹ = exp (-t) := by simp [exp_neg]
  rw [h, Real.cosh_eq]

noncomputable def J_bit_val : ℝ := J phi

theorem J_bit_eq_cosh : J_bit_val = cosh (log phi) - 1 := by
  unfold J_bit_val
  have hphi : phi > 0 := phi_pos
  have h_exp_log : exp (log phi) = phi := exp_log hphi
  calc J phi = J (exp (log phi)) := by rw [h_exp_log]
    _ = cosh (log phi) - 1 := J_exp_eq_cosh (log phi)

theorem J_bit_pos : J_bit_val > 0 := by
  rw [J_bit_eq_cosh]
  have hphi : phi > 1 := one_lt_phi
  have h_log_pos : log phi > 0 := log_pos hphi

  have h_cosh_gt : 1 < cosh (log phi) := Real.one_lt_cosh.mpr h_log_pos.ne'
  linarith

theorem J_bit_explicit : J_bit_val = (phi + phi⁻¹) / 2 - 1 := rfl

theorem J_bit_eq_phi_minus : J_bit_val = phi - 3/2 := by
  unfold J_bit_val J

  have h_inv : phi⁻¹ = phi - 1 := by
    have hphi_ne : phi ≠ 0 := phi_pos.ne'
    have hsq : phi^2 = phi + 1 := phi_sq_eq
    have : phi * phi = phi + 1 := by rw [← sq]; exact hsq
    field_simp at this ⊢
    linarith
  rw [h_inv]
  ring

theorem J_bit_bounds : 0.11 < J_bit_val ∧ J_bit_val < 0.12 := by
  rw [J_bit_eq_phi_minus]
  constructor
  · have h := phi_gt_onePointSixOne
    linarith
  · have h := phi_lt_onePointSixTwo
    linarith

def cube_faces (D : ℕ) : ℕ := 2 * D

theorem Q3_faces : cube_faces 3 = 6 := rfl

def cube_vertices (D : ℕ) : ℕ := 2^D

theorem Q3_vertices : cube_vertices 3 = 8 := rfl

noncomputable def J_curv (lam : ℝ) : ℝ := 2 * lam^2

theorem J_curv_zero : J_curv 0 = 0 := by simp [J_curv]

theorem J_curv_nonneg (lam : ℝ) : J_curv lam ≥ 0 := by
  unfold J_curv
  have h : lam^2 ≥ 0 := sq_nonneg lam
  linarith

noncomputable def lambda_rec_from_Jbit : ℝ := sqrt (J_bit_val / 2)

theorem lambda_rec_from_Jbit_pos : lambda_rec_from_Jbit > 0 := by
  unfold lambda_rec_from_Jbit
  exact sqrt_pos.mpr (div_pos J_bit_pos (by norm_num : (2 : ℝ) > 0))

theorem extremum_condition : J_curv lambda_rec_from_Jbit = J_bit_val := by
  unfold J_curv lambda_rec_from_Jbit
  have h : J_bit_val / 2 ≥ 0 := le_of_lt (div_pos J_bit_pos (by norm_num))
  rw [sq_sqrt h]
  ring

theorem extremum_unique (lam : ℝ) (hlam : lam > 0) (h_eq : J_curv lam = J_bit_val) :
    lam = lambda_rec_from_Jbit := by
  unfold J_curv at h_eq
  unfold lambda_rec_from_Jbit
  have h1 : lam^2 = J_bit_val / 2 := by linarith
  have h2 : lam = sqrt (lam^2) := (sqrt_sq (le_of_lt hlam)).symm
  rw [h1] at h2
  exact h2

noncomputable def solid_angle_per_octant : ℝ := Real.pi / 2

def num_octants : ℕ := 8

noncomputable def total_solid_angle : ℝ := 4 * Real.pi

theorem octants_cover_sphere :
    (num_octants : ℝ) * solid_angle_per_octant = total_solid_angle := by
  simp [num_octants, solid_angle_per_octant, total_solid_angle]
  ring

noncomputable def ell_P : ℝ := sqrt (hbar * G / c^3)

theorem ell_P_pos : ell_P > 0 := by
  unfold ell_P
  apply sqrt_pos.mpr
  apply div_pos
  · exact mul_pos hbar_pos G_pos
  · exact pow_pos c_pos 3

noncomputable def lambda_rec_SI : ℝ := sqrt (4 * Real.log 2 * hbar * G / c^3)

theorem lambda_rec_SI_pos : lambda_rec_SI > 0 := by
  unfold lambda_rec_SI
  apply sqrt_pos.mpr
  apply div_pos
  · exact mul_pos (mul_pos (mul_pos (by norm_num) log_two_pos') hbar_pos) G_pos
  · exact pow_pos c_pos 3

theorem lambda_rec_over_ell_P :
    lambda_rec_SI / ell_P = 2 * sqrt (Real.log 2) := by
  unfold lambda_rec_SI ell_P
  have hc3_pos : c^3 > 0 := pow_pos c_pos 3
  have hhG_pos : hbar * G > 0 := mul_pos hbar_pos G_pos
  have hlog_pos := log_two_pos'
  have h4 : (0:ℝ) ≤ 4 * Real.log 2 := by positivity
  rw [show 4 * Real.log 2 * hbar * G / c ^ 3 = (4 * Real.log 2) * (hbar * G / c ^ 3) by ring,
    sqrt_mul h4, show (4 : ℝ) * Real.log 2 = 2 ^ 2 * Real.log 2 by norm_num,
    sqrt_mul (by norm_num) (Real.log 2), sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hne : sqrt (hbar * G / c ^ 3) ≠ 0 :=
    (sqrt_pos.mpr (div_pos hhG_pos hc3_pos)).ne'
  field_simp

theorem two_sqrt_log_two_approx : abs (2 * sqrt (Real.log 2) - 1.665) < 0.001 := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hsq_lo : (0.83255 : ℝ) < Real.sqrt (Real.log 2) := by
    have h : (0.83255 : ℝ) ^ 2 < Real.log 2 := by nlinarith
    exact (Real.lt_sqrt (by norm_num)).mpr h
  have hsq_hi : Real.sqrt (Real.log 2) < (0.83256 : ℝ) := by
    have h : Real.log 2 < (0.83256 : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_lt' (by norm_num)).mpr h
  rw [abs_lt]
  constructor <;> linarith

theorem planck_gate_identity :
    4 * Real.log 2 * hbar * G = c^3 * lambda_rec^2 := by
  unfold G lambda_rec hbar c ell0 cLagLock tau0 tick
  simp only [one_pow, mul_one]
  have hlog : Real.log 2 ≠ 0 := log_two_pos'.ne'
  have hphi5 : phi ^ (-(5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos phi_pos _).ne'
  field_simp

theorem planck_gate_normalized :
    c^3 * lambda_rec^2 / (4 * Real.log 2 * hbar * G) = 1 := by
  have h := planck_gate_identity
  have hne : 4 * Real.log 2 * hbar * G ≠ 0 := by
    apply mul_ne_zero
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) log_two_pos'.ne'
    · exact hbar_pos.ne'
    · exact G_pos.ne'
  rw [div_eq_one_iff_eq hne]
  exact h.symm

end PlanckScaleMatching
end Constants
end RecognitionPhysics.Derivation
