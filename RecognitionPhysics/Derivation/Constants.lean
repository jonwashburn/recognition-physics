import Mathlib
import RecognitionPhysics.Derivation.Cost

/-!
# A choice of units and its consequences

The golden ratio is (1 + √5)/2. This file proves exact power identities,
irrationality and rational bounds. It sets the tick, length step and
speed to one. With the specified action and gravitational normalization,
it proves ℏ = φ⁻⁵ and κ ℏ = 2π / log 2. The latter identity uses the
definition of G in this file. Comparing a dimensional value to an SI
measurement requires a separate calibration.
-/

namespace RecognitionPhysics.Derivation
namespace Constants

@[simp] def tick : ℝ := 1

abbrev τ₀ : ℝ := tick

def octave : ℝ := 8 * tick

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

lemma phi_pos : 0 < phi := by
  have htwo : 0 < (2 : ℝ) := by norm_num

  have hroot_pos : 0 < Real.sqrt 5 := by
    have : (0 : ℝ) < 5 := by norm_num
    exact Real.sqrt_pos.mpr this
  have hnum_pos : 0 < 1 + Real.sqrt 5 := by exact add_pos_of_pos_of_nonneg (by norm_num) (le_of_lt hroot_pos)
  simpa [phi] using (div_pos hnum_pos htwo)

lemma one_lt_phi : 1 < phi := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hsqrt_gt : Real.sqrt 1 < Real.sqrt 5 := by
    simpa [Real.sqrt_one] using (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 5))
  have h2lt : (2 : ℝ) < 1 + Real.sqrt 5 := by
    have h1lt : (1 : ℝ) < Real.sqrt 5 := by simpa [Real.sqrt_one] using hsqrt_gt
    linarith
  have hdiv : (2 : ℝ) / 2 < (1 + Real.sqrt 5) / 2 := (div_lt_div_of_pos_right h2lt htwo)
  have hone_lt : 1 < (1 + Real.sqrt 5) / 2 := by simpa using hdiv
  simpa [phi] using hone_lt

lemma phi_ge_one : 1 ≤ phi := le_of_lt one_lt_phi
lemma phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos
lemma phi_ne_one : phi ≠ 1 := ne_of_gt one_lt_phi

lemma phi_lt_two : phi < 2 := by
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    have h5_lt_9 : (5 : ℝ) < 9 := by norm_num
    have h9_eq : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (3 : ℝ) ≥ 0)]
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) h5_lt_9
    rwa [h9_eq] at this
  have hnum_lt : 1 + Real.sqrt 5 < 4 := by linarith
  have : (1 + Real.sqrt 5) / 2 < 4 / 2 := div_lt_div_of_pos_right hnum_lt (by norm_num)
  simp only [phi]
  linarith

theorem phi_irrational : Irrational phi := by

  have h_eq : phi = Real.goldenRatio := rfl
  rw [h_eq]
  exact Real.goldenRatio_irrational

lemma phi_sq_eq : phi^2 = phi + 1 := by
  simp only [phi]
  have h5_pos : (0 : ℝ) ≤ 5 := by norm_num
  have hsq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt h5_pos
  ring_nf
  linear_combination (1/4) * hsq

lemma phi_gt_onePointFive : (1.5 : ℝ) < phi := by
  simp only [phi]
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have h : (2 : ℝ)^2 < 5 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

lemma phi_lt_onePointSixTwo : phi < (1.62 : ℝ) := by
  simp only [phi]
  have h5 : Real.sqrt 5 < (2.24 : ℝ) := by
    have h : (5 : ℝ) < (2.24 : ℝ)^2 := by norm_num
    have h24_pos : (0 : ℝ) ≤ 2.24 := by norm_num
    rw [← Real.sqrt_sq h24_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

lemma phi_gt_onePointSixOne : (1.61 : ℝ) < phi := by
  simp only [phi]
  have h5 : (2.22 : ℝ) < Real.sqrt 5 := by
    have h : (2.22 : ℝ)^2 < 5 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.22)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

lemma phi_squared_bounds : (2.5 : ℝ) < phi^2 ∧ phi^2 < 2.7 := by
  rw [phi_sq_eq]
  have h1 := phi_gt_onePointFive
  have h2 := phi_lt_onePointSixTwo
  constructor <;> linarith

lemma phi_cubed_eq : phi^3 = 2 * phi + 1 := by
  calc phi^3 = phi * phi^2 := by ring
    _ = phi * (phi + 1) := by rw [phi_sq_eq]
    _ = phi^2 + phi := by ring
    _ = (phi + 1) + phi := by rw [phi_sq_eq]
    _ = 2 * phi + 1 := by ring

lemma phi_fourth_eq : phi^4 = 3 * phi + 2 := by
  calc phi^4 = phi * phi^3 := by ring
    _ = phi * (2 * phi + 1) := by rw [phi_cubed_eq]
    _ = 2 * phi^2 + phi := by ring
    _ = 2 * (phi + 1) + phi := by rw [phi_sq_eq]
    _ = 3 * phi + 2 := by ring

lemma phi_fifth_eq : phi^5 = 5 * phi + 3 := by
  calc phi^5 = phi * phi^4 := by ring
    _ = phi * (3 * phi + 2) := by rw [phi_fourth_eq]
    _ = 3 * phi^2 + 2 * phi := by ring
    _ = 3 * (phi + 1) + 2 * phi := by rw [phi_sq_eq]
    _ = 5 * phi + 3 := by ring

lemma phi_cubed_bounds : (4.0 : ℝ) < phi^3 ∧ phi^3 < 4.25 := by
  rw [phi_cubed_eq]
  have h1 := phi_gt_onePointFive
  have h2 := phi_lt_onePointSixTwo
  constructor <;> linarith

lemma phi_fourth_bounds : (6.5 : ℝ) < phi^4 ∧ phi^4 < 6.9 := by
  rw [phi_fourth_eq]
  have h1 := phi_gt_onePointFive
  have h2 := phi_lt_onePointSixTwo
  constructor <;> linarith

lemma phi_fifth_bounds : (10.7 : ℝ) < phi^5 ∧ phi^5 < 11.3 := by
  rw [phi_fifth_eq]
  have h1 := phi_gt_onePointSixOne
  have h2 := phi_lt_onePointSixTwo
  constructor <;> linarith

lemma phi_sixth_eq : phi^6 = 8 * phi + 5 := by
  calc phi^6 = phi * phi^5 := by ring
    _ = phi * (5 * phi + 3) := by rw [phi_fifth_eq]
    _ = 5 * phi^2 + 3 * phi := by ring
    _ = 5 * (phi + 1) + 3 * phi := by rw [phi_sq_eq]
    _ = 8 * phi + 5 := by ring

lemma phi_seventh_eq : phi^7 = 13 * phi + 8 := by
  calc phi^7 = phi * phi^6 := by ring
    _ = phi * (8 * phi + 5) := by rw [phi_sixth_eq]
    _ = 8 * phi^2 + 5 * phi := by ring
    _ = 8 * (phi + 1) + 5 * phi := by rw [phi_sq_eq]
    _ = 13 * phi + 8 := by ring

lemma phi_eighth_eq : phi^8 = 21 * phi + 13 := by
  calc phi^8 = phi * phi^7 := by ring
    _ = phi * (13 * phi + 8) := by rw [phi_seventh_eq]
    _ = 13 * phi^2 + 8 * phi := by ring
    _ = 13 * (phi + 1) + 8 * phi := by rw [phi_sq_eq]
    _ = 21 * phi + 13 := by ring

lemma phi_ninth_eq : phi^9 = 34 * phi + 21 := by
  calc phi^9 = phi * phi^8 := by ring
    _ = phi * (21 * phi + 13) := by rw [phi_eighth_eq]
    _ = 21 * phi^2 + 13 * phi := by ring
    _ = 21 * (phi + 1) + 13 * phi := by rw [phi_sq_eq]
    _ = 34 * phi + 21 := by ring

lemma phi_tenth_eq : phi^10 = 55 * phi + 34 := by
  calc phi^10 = phi * phi^9 := by ring
    _ = phi * (34 * phi + 21) := by rw [phi_ninth_eq]
    _ = 34 * phi^2 + 21 * phi := by ring
    _ = 34 * (phi + 1) + 21 * phi := by rw [phi_sq_eq]
    _ = 55 * phi + 34 := by ring

lemma phi_eleventh_eq : phi^11 = 89 * phi + 55 := by
  calc phi^11 = phi * phi^10 := by ring
    _ = phi * (55 * phi + 34) := by rw [phi_tenth_eq]
    _ = 55 * phi^2 + 34 * phi := by ring
    _ = 55 * (phi + 1) + 34 * phi := by rw [phi_sq_eq]
    _ = 89 * phi + 55 := by ring

@[simp] noncomputable def alphaLock : ℝ := (1 - 1 / phi) / 2

lemma two_mul_alphaLock : 2 * alphaLock = 1 - 1 / phi := by
  unfold alphaLock
  ring_nf

lemma alphaLock_pos : 0 < alphaLock := by
  have hphi := one_lt_phi
  unfold alphaLock
  have : 1 / phi < 1 := (div_lt_one phi_pos).mpr hphi
  linarith

lemma alphaLock_lt_one : alphaLock < 1 := by
  have hpos : 0 < phi := phi_pos
  unfold alphaLock
  have : 1 / phi > 0 := one_div_pos.mpr hpos
  linarith

@[simp] noncomputable def cLagLock : ℝ := phi ^ (-(5 : ℝ))

lemma cLagLock_pos : 0 < cLagLock := by
  have hphi : 0 < phi := phi_pos
  unfold cLagLock
  exact Real.rpow_pos_of_pos hphi (-(5 : ℝ))

noncomputable def J_bit : ℝ := Real.log phi

noncomputable def E_coh : ℝ := cLagLock

lemma E_coh_pos : 0 < E_coh := cLagLock_pos

@[simp] noncomputable def tau0 : ℝ := tick

lemma tau0_pos : 0 < tau0 := by
  simp [tau0, tick]

noncomputable def hbar : ℝ := cLagLock * tau0

lemma hbar_pos : 0 < hbar := mul_pos cLagLock_pos tau0_pos

lemma hbar_eq_phi_inv_fifth : hbar = phi ^ (-(5 : ℝ)) := by
  unfold hbar cLagLock tau0 tick
  simp

theorem hbar_positive : hbar > 0 := hbar_pos

theorem hbar_lt_one : hbar < 1 := by
  rw [hbar_eq_phi_inv_fifth]
  have h1 : phi ^ (5 : ℝ) > 1 := by
    have hphi : phi > 1 := one_lt_phi
    have hexp : (5 : ℝ) > 0 := by norm_num
    have h1_lt : (1 : ℝ) < phi ^ (5 : ℝ) := by
      rw [← Real.one_rpow (5 : ℝ)]
      apply Real.rpow_lt_rpow
      · norm_num
      · linarith
      · norm_num
    linarith
  have h2 : phi ^ (-(5 : ℝ)) = 1 / (phi ^ (5 : ℝ)) := by
    rw [show (-(5 : ℝ)) = - (5 : ℝ) by norm_num]
    rw [Real.rpow_neg]
    · ring
    · exact le_of_lt phi_pos
  rw [h2]
  have h3 : phi ^ (5 : ℝ) > 0 := by positivity
  apply (div_lt_iff₀ h3).mpr
  linarith

theorem hbar_action_identity : hbar = E_coh * tau0 := rfl

theorem hbar_bounds : (0.088 : ℝ) < hbar ∧ hbar < (0.093 : ℝ) := by
  rw [hbar_eq_phi_inv_fifth]
  have h1 : (1.61 : ℝ) < phi := phi_gt_onePointSixOne
  have h2 : phi < (1.62 : ℝ) := phi_lt_onePointSixTwo

  have h_phi5_lower : phi ^ (5 : ℝ) > (1.61 : ℝ) ^ (5 : ℝ) := by
    apply Real.rpow_lt_rpow
    · linarith
    · linarith
    · norm_num
  have h_phi5_upper : phi ^ (5 : ℝ) < (1.62 : ℝ) ^ (5 : ℝ) := by
    apply Real.rpow_lt_rpow
    · linarith
    · linarith
    · norm_num

  have hbar_lower : phi ^ (-(5 : ℝ)) > (0.088 : ℝ) := by
    have h_inv : phi ^ (-(5 : ℝ)) = 1 / (phi ^ (5 : ℝ)) := by
      rw [show (-(5 : ℝ)) = - (5 : ℝ) by norm_num]
      rw [Real.rpow_neg]
      · ring
      · exact le_of_lt phi_pos
    rw [h_inv]

    have h_div : 1 / (phi ^ (5 : ℝ)) > 1 / ((1.62 : ℝ) ^ (5 : ℝ)) := by
      apply (one_div_lt_one_div (by positivity) (by positivity)).mpr
      linarith [h_phi5_upper]
    have h_numeric : 1 / ((1.62 : ℝ) ^ (5 : ℝ)) > (0.088 : ℝ) := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hbar_upper : phi ^ (-(5 : ℝ)) < (0.093 : ℝ) := by
    have h_inv : phi ^ (-(5 : ℝ)) = 1 / (phi ^ (5 : ℝ)) := by
      rw [show (-(5 : ℝ)) = - (5 : ℝ) by norm_num]
      rw [Real.rpow_neg]
      · ring
      · exact le_of_lt phi_pos
    rw [h_inv]

    have h_div : 1 / (phi ^ (5 : ℝ)) < 1 / ((1.61 : ℝ) ^ (5 : ℝ)) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      linarith [h_phi5_lower]
    have h_numeric : 1 / ((1.61 : ℝ) ^ (5 : ℝ)) < (0.093 : ℝ) := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  exact ⟨hbar_lower, hbar_upper⟩

@[simp] noncomputable def c : ℝ := 1

lemma c_pos : 0 < c := by
  simp [c]

@[simp] noncomputable def ell0 : ℝ := 1

lemma ell0_pos : 0 < ell0 := by
  simp [ell0]

lemma c_ell0_tau0 : c * tau0 = ell0 := by
  simp [c, tau0, ell0, tick]

noncomputable def lambda_rec : ℝ := ell0

lemma lambda_rec_pos : 0 < lambda_rec := by
  simp [lambda_rec]

noncomputable def G : ℝ := (lambda_rec^2) * (c^3) / (4 * Real.log 2 * hbar)

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

noncomputable def bitNorm : ℝ := 4 * Real.log 2

lemma bitNorm_pos : 0 < bitNorm := by
  unfold bitNorm; have := log_two_pos'; positivity

lemma bitNorm_ne_zero : bitNorm ≠ 0 := bitNorm_pos.ne'

lemma G_eq_bitNorm_form : G = (lambda_rec^2) * (c^3) / (bitNorm * hbar) := rfl

lemma bitNorm_bounds : (2.7725887 : ℝ) < bitNorm ∧ bitNorm < 2.7725888 := by
  unfold bitNorm
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

lemma G_pos : 0 < G := by
  unfold G
  apply div_pos
  · apply mul_pos
    · exact pow_pos lambda_rec_pos 2
    · exact pow_pos c_pos 3
  · apply mul_pos
    · exact mul_pos (by norm_num) log_two_pos'
    · exact hbar_pos

noncomputable def kappa_einstein : ℝ := 8 * Real.pi * G / (c^4)

lemma kappa_einstein_eq : kappa_einstein = 2 * Real.pi * phi ^ (5 : ℝ) / Real.log 2 := by
  unfold kappa_einstein G hbar cLagLock lambda_rec ell0 c tau0 tick
  simp only [one_pow, mul_one, div_one]
  have hlog : Real.log 2 ≠ 0 := log_two_pos'.ne'
  rw [Real.rpow_neg phi_pos.le]
  have hphi : phi ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos phi_pos _).ne'
  field_simp
  ring

lemma kappa_einstein_mul_hbar : kappa_einstein * hbar = 2 * Real.pi / Real.log 2 := by
  unfold kappa_einstein G c
  have hlog : Real.log 2 ≠ 0 := log_two_pos'.ne'
  have hh := hbar_pos.ne'
  simp only [one_pow, div_one, lambda_rec, ell0]
  field_simp
  ring

lemma kappa_einstein_pos : 0 < kappa_einstein := by
  unfold kappa_einstein
  apply div_pos
  · apply mul_pos
    · apply mul_pos
      · norm_num
      · exact Real.pi_pos
    · exact G_pos
  · exact pow_pos c_pos 4

structure RSUnits where
  tau0 : ℝ
  ell0 : ℝ
  c    : ℝ
  c_ell0_tau0 : c * tau0 = ell0

@[simp] noncomputable def K : ℝ := phi ^ (1/2 : ℝ)

@[simp] lemma K_def : K = phi ^ (1/2 : ℝ) := rfl

lemma K_pos : 0 < K := by

  simpa [K] using Real.rpow_pos_of_pos phi_pos (1/2 : ℝ)

lemma K_nonneg : 0 ≤ K := le_of_lt K_pos

lemma one_lt_phiPointSixOne : (1.6 : ℝ) < phi := by linarith [phi_gt_onePointSixOne]

lemma phi_gt_one : 1 < phi := one_lt_phi

lemma phi_approx : phi < (1.62 : ℝ) := phi_lt_onePointSixTwo

lemma Jcost_phi_val : Cost.Jcost phi = phi - 3 / 2 := by
  rw [Cost.Jcost_eq_sq phi_ne_zero]
  have hphi_sq : phi ^ 2 = phi + 1 := phi_sq_eq
  rw [div_eq_iff (by linarith [phi_pos] : 2 * phi ≠ 0)]
  nlinarith [phi_pos, hphi_sq]

lemma Jcost_phi_pos : 0 < Cost.Jcost phi :=
  Cost.Jcost_pos_of_ne_one _ phi_pos phi_ne_one

end Constants
end RecognitionPhysics.Derivation
