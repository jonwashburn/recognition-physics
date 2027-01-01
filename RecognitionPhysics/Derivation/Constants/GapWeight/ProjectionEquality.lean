import RecognitionPhysics.Derivation.Constants.GapWeight.Formula
import RecognitionPhysics.Derivation.Constants.GapWeight.Projection
import RecognitionPhysics.Derivation.Constants.GapWeight.ProjectionAlgebra
import RecognitionPhysics.Spectral.DFT8
import RecognitionPhysics.Derivation.Constants.GapWeight

namespace RecognitionPhysics.Derivation
namespace Constants
namespace GapWeight
namespace ProjectionEquality

open scoped BigOperators
open Real
open RecognitionPhysics.Spectral (omega8 dft8_entry star_omega8 omega8_pow_8)
open ProjectionAlgebra

noncomputable def omega_conj : ℂ := Complex.exp (Real.pi * Complex.I / 4)

lemma star_omega8_eq_omega8_pow7 : star omega8 = omega8 ^ 7 := by
  rw [star_omega8]
  exact RecognitionPhysics.Spectral.omega8_inv_eq_pow7

lemma star_omega8_eq_omega_conj : star omega8 = omega_conj := by
  simp only [omega8, omega_conj, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := Complex.conj_ofReal 4
  simp only [h4]
  ring

lemma omega_conj_pow_8 : omega_conj ^ 8 = 1 := by
  rw [← star_omega8_eq_omega_conj, ← star_pow, omega8_pow_8, star_one]

lemma star_omega8_pow_eq_omega_conj_pow (n : ℕ) : star (omega8 ^ n) = omega_conj ^ n := by
  rw [star_pow, star_omega8_eq_omega_conj]

lemma star_dft8_entry_eq (t k : Fin 8) :
    star (dft8_entry t k) = omega_conj ^ (t.val * k.val) / Real.sqrt 8 := by
  simp only [dft8_entry, star_div₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← star_omega8_pow_eq_omega_conj_pow]
  rfl

lemma phiDFTCoeff_omega_conj (k : Fin 8) :
    phiDFTCoeff k = (1 / Real.sqrt 8 : ℂ) *
      ∑ t : Fin 8, (phiPatternComplex t) * omega_conj ^ (t.val * k.val) := by
  unfold phiDFTCoeff
  have h_terms : ∀ t : Fin 8, star (dft8_entry t k) * phiPatternComplex t =
      phiPatternComplex t * omega_conj ^ (t.val * k.val) / Real.sqrt 8 := by
    intro t
    rw [star_dft8_entry_eq, div_mul_eq_mul_div, mul_comm]
  simp_rw [h_terms]
  rw [← Finset.sum_div, one_div, inv_mul_eq_div]

lemma phiDFTAmplitude_omega_conj (k : Fin 8) :
    phiDFTAmplitude k = (1 / 8 : ℝ) *
      Complex.normSq (∑ t : Fin 8, (phiPatternComplex t) * omega_conj ^ (t.val * k.val)) := by
  unfold phiDFTAmplitude
  rw [phiDFTCoeff_omega_conj, Complex.normSq_mul]
  have h1 : Complex.normSq (1 / Real.sqrt 8 : ℂ) = 1 / 8 := by
    rw [Complex.normSq_div, Complex.normSq_one]
    simp only [Complex.normSq_ofReal]
    have hsqrt_sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    rw [hsqrt_sq]
  rw [h1]

lemma phiPatternComplex_normSq (t : Fin 8) :
    Complex.normSq (phiPatternComplex t) = phi ^ (2 * t.val) := by
  unfold phiPatternComplex phiPattern
  simp only [Complex.normSq_ofReal]
  have h_eq : t.val + t.val = 2 * t.val := by omega
  rw [← pow_add, h_eq]

lemma phi_sq_sub_one : phi^2 - 1 = phi := by
  have h := phi_sq_eq
  linarith

noncomputable def phiPatternTimeDomainEnergy : ℝ :=
  ∑ t : Fin 8, phi ^ (2 * t.val)

lemma phiPatternTimeDomainEnergy_closed_form :
    phiPatternTimeDomainEnergy = (phi^16 - 1) / phi := by
  unfold phiPatternTimeDomainEnergy
  have hφ2 : phi^2 ≠ 1 := by
    have h := one_lt_phi
    have h2 : 1 < phi^2 := by nlinarith
    exact ne_of_gt h2
  have h_ne : phi^2 - 1 ≠ 0 := sub_ne_zero.mpr hφ2
  have htelescope : (∑ t : Fin 8, (phi^2)^t.val) * (phi^2 - 1) = (phi^2)^8 - 1 := by
    have hexpand : ∑ t : Fin 8, (phi^2)^t.val =
        (phi^2)^0 + (phi^2)^1 + (phi^2)^2 + (phi^2)^3 +
        (phi^2)^4 + (phi^2)^5 + (phi^2)^6 + (phi^2)^7 := by
      simp [Fin.sum_univ_eight]
    rw [hexpand]; ring
  have h_sum : ∑ t : Fin 8, (phi^2)^t.val = ((phi^2)^8 - 1) / (phi^2 - 1) :=
    (eq_div_iff h_ne).mpr htelescope
  have hpow_rewrite : ∀ t : Fin 8, phi ^ (2 * t.val) = (phi^2)^t.val := fun t => by
    rw [pow_mul]
  simp_rw [hpow_rewrite, h_sum, phi_sq_sub_one]
  have hpow16 : (phi^2)^8 = phi^16 := by ring
  rw [hpow16]

theorem normalized_eight_energy (v : Fin 8 → ℂ) :
    (∑ k : Fin 8, Complex.normSq (RecognitionPhysics.Spectral.dft_coefficients v k)) =
      ∑ t : Fin 8, Complex.normSq (v t) := by
  have hnorm (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hstar (k : Fin 8) : star (RecognitionPhysics.Spectral.dft_coefficients v k) =
      ∑ t : Fin 8, star (v t) * dft8_entry t k := by
    simp only [RecognitionPhysics.Spectral.dft_coefficients, star_sum, star_mul, star_star]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, hnorm]
  simp_rw [hstar, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro t _
  calc
    _ = star (v t) * ∑ k, RecognitionPhysics.Spectral.dft_coefficients v k * dft8_entry t k := by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl ?_
       intro k _
       ring
    _ = _ := by rw [← RecognitionPhysics.Spectral.inverse_dft_expansion v t]

theorem parseval_phi_pattern : phiDFTEnergyTotal = phiPatternTimeDomainEnergy := by
  change (∑ k : Fin 8, Complex.normSq (RecognitionPhysics.Spectral.dft_coefficients phiPatternComplex k)) = _
  rw [normalized_eight_energy]
  unfold phiPatternTimeDomainEnergy
  simp_rw [phiPatternComplex_normSq]

theorem phiDFTEnergyTotal_closed_form :
    phiDFTEnergyTotal = (phi^16 - 1) / phi := by
  rw [parseval_phi_pattern, phiPatternTimeDomainEnergy_closed_form]

lemma phiDFT_denominator (k : Fin 8) :
    Complex.normSq (omega_conj ^ k.val * (phi : ℂ) - 1) =
    phi^2 - 2 * phi * Real.cos (k.val * Real.pi / 4) + 1 := by
  have h_omega : omega_conj ^ k.val = Complex.exp (k.val * Real.pi * Complex.I / 4) := by
    simp only [omega_conj]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [h_omega]
  have h_theta : (k.val : ℂ) * Real.pi * Complex.I / 4 = (k.val * Real.pi / 4) * Complex.I := by ring
  rw [h_theta, Complex.exp_mul_I]
  set θ : ℝ := k.val * Real.pi / 4 with hθ_def
  have h_goal_θ : (k.val : ℂ) * Real.pi / 4 = (θ : ℂ) := by simp only [hθ_def]; push_cast; ring
  simp only [h_goal_θ]
  have hcos : Complex.cos (↑θ : ℂ) = (Real.cos θ : ℂ) := (Complex.ofReal_cos θ).symm
  have hsin : Complex.sin (↑θ : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
  rw [hcos, hsin]
  have h1 : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) * ↑phi - 1 =
            (↑(phi * Real.cos θ - 1) : ℂ) + (↑(phi * Real.sin θ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.normSq_add_mul_I]
  set c := Real.cos θ with hc_def
  set s := Real.sin θ with hs_def
  have h2 : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (phi * c - 1) ^ 2 + (phi * s) ^ 2
      = phi^2 * c^2 - 2 * phi * c + 1 + phi^2 * s^2 := by ring
    _ = phi^2 * (c^2 + s^2) - 2 * phi * c + 1 := by ring
    _ = phi^2 * 1 - 2 * phi * c + 1 := by rw [h2]
    _ = phi^2 - 2 * phi * c + 1 := by ring

lemma omega_conj_abs : ‖omega_conj‖ = 1 := by
  simp only [omega_conj]
  have h : (↑π * Complex.I / 4 : ℂ) = (↑(π / 4) * Complex.I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma phiDFT_geometric_sum (k : Fin 8) (hk : k.val ≠ 0) :
    ∑ t : Fin 8, phiPatternComplex t * omega_conj ^ (t.val * k.val) =
    ((phi : ℂ)^8 - 1) / ((phi : ℂ) * omega_conj ^ k.val - 1) := by

  let z : ℂ := (phi : ℂ) * omega_conj ^ k.val

  have h_sum_eq : ∑ t : Fin 8, phiPatternComplex t * omega_conj ^ (t.val * k.val) =
                  ∑ t : Fin 8, z ^ t.val := by
    congr 1; ext t
    simp only [phiPatternComplex, phiPattern, z]
    rw [mul_pow, ← pow_mul, mul_comm k.val t.val]
    push_cast; ring
  rw [h_sum_eq]

  have h_z_ne_one : z ≠ 1 := by
    intro h_eq

    have h1 : ‖z‖ = phi := by
      simp only [z, norm_mul, norm_pow, omega_conj_abs, one_pow, mul_one]
      exact (Complex.norm_of_nonneg (le_of_lt phi_pos))
    have h2 : ‖(1 : ℂ)‖ = 1 := norm_one
    rw [h_eq, h2] at h1
    exact ne_of_gt one_lt_phi h1.symm

  have h_z8 : z^8 = (phi : ℂ)^8 := by
    simp only [z]
    rw [mul_pow]
    have h_omega8 : (omega_conj ^ k.val)^8 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omega_conj_pow_8, one_pow]
    rw [h_omega8, mul_one]

  have h_geom : ∑ t : Fin 8, z ^ t.val = (z^8 - 1) / (z - 1) := by
    have h_expand : ∑ t : Fin 8, z ^ t.val = z^0 + z^1 + z^2 + z^3 + z^4 + z^5 + z^6 + z^7 := by
      simp [Fin.sum_univ_eight]
    have h_telescope : (z^0 + z^1 + z^2 + z^3 + z^4 + z^5 + z^6 + z^7) * (z - 1) = z^8 - 1 := by ring
    have h_ne : z - 1 ≠ 0 := sub_ne_zero.mpr h_z_ne_one
    rw [h_expand]
    exact (eq_div_iff h_ne).mpr h_telescope
  rw [h_geom, h_z8]

lemma phiDFTAmplitude_closed_form {k : Fin 8} (hk_val : k.val ≠ 0) :
    phiDFTAmplitude k = (phi^8 - 1)^2 / (8 * (phi^2 - 2 * phi * Real.cos (k.val * Real.pi / 4) + 1)) := by

  rw [phiDFTAmplitude_omega_conj]

  rw [phiDFT_geometric_sum k hk_val]

  have h_num_real : Complex.normSq ((phi : ℂ)^8 - 1) = (phi^8 - 1)^2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    simp only [Complex.normSq_ofReal]

    ring
  have h_denom := phiDFT_denominator k

  have h_div_normSq : Complex.normSq (((phi : ℂ)^8 - 1) / ((phi : ℂ) * omega_conj ^ k.val - 1)) =
      Complex.normSq ((phi : ℂ)^8 - 1) / Complex.normSq ((phi : ℂ) * omega_conj ^ k.val - 1) :=
    Complex.normSq_div _ _
  rw [h_div_normSq, h_num_real]

  have h_comm : (phi : ℂ) * omega_conj ^ k.val - 1 = omega_conj ^ k.val * (phi : ℂ) - 1 := by ring
  rw [h_comm, h_denom]

  have h_denom_pos : phi^2 - 2 * phi * cos (k.val * π / 4) + 1 > 0 := by

    have h_phi_gt := one_lt_phi
    have hcos := Real.cos_le_one (k.val * π / 4)
    nlinarith [sq_nonneg (phi - cos (k.val * π / 4)), sq_nonneg (sin (k.val * π / 4)),
               Real.cos_sq_add_sin_sq (k.val * π / 4)]
  have h_denom_ne : phi^2 - 2 * phi * cos (k.val * π / 4) + 1 ≠ 0 := ne_of_gt h_denom_pos
  field_simp [h_denom_ne]

lemma w8_projected_expanded :
    w8_projected = 64 * w8_dft_candidate * phi / (phi^16 - 1) := by
  unfold w8_projected
  rw [projectionScale_eq, phiDFTEnergyTotal_closed_form]
  have h1 : phi ^ 16 - 1 ≠ 0 := by
    have hp : phi > 1 := one_lt_phi
    have h16 : phi ^ 16 > 1 := one_lt_pow₀ hp (by norm_num : 16 ≠ 0)
    linarith
  have h2 : phi ≠ 0 := ne_of_gt phi_pos
  field_simp [h1, h2]

set_option maxHeartbeats 2000000 in
theorem w8_dft_candidate_eq_projection_sum :
    w8_dft_candidate = (phi^8 - 1)^2 / 8 * projection_sum := by
  classical

  unfold w8_dft_candidate
  rw [Finset.sum_filter]
  change (∑ k : Fin 8, if k ≠ 0 then phiDFTAmplitude k * geometricWeight k else 0) =
    (phi ^ 8 - 1) ^ 2 / 8 * projection_sum

  simp [Fin.sum_univ_eight]

  have hs2 : (Real.sqrt 2) / 2 = (Real.sqrt 2) * (1/2 : ℝ) := by ring
  rcases cos_multiples_of_pi_div_4 with ⟨_, hcos1, hcos2, hcos3, hcos4, hcos5, hcos6, hcos7⟩

  have hA1 := phiDFTAmplitude_closed_form (k := (1 : Fin 8)) (hk_val := by decide)
  have hA2 := phiDFTAmplitude_closed_form (k := (2 : Fin 8)) (hk_val := by decide)
  have hA3 := phiDFTAmplitude_closed_form (k := (3 : Fin 8)) (hk_val := by decide)
  have hA4 := phiDFTAmplitude_closed_form (k := (4 : Fin 8)) (hk_val := by decide)
  have hA5 := phiDFTAmplitude_closed_form (k := (5 : Fin 8)) (hk_val := by decide)
  have hA6 := phiDFTAmplitude_closed_form (k := (6 : Fin 8)) (hk_val := by decide)
  have hA7 := phiDFTAmplitude_closed_form (k := (7 : Fin 8)) (hk_val := by decide)

  have hw1 : geometricWeight (1 : Fin 8) = (2 - Real.sqrt 2) / 4 * phi ^ (-1 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (1 : Fin 8).val ≠ 0)]
    have h1 : ((1 : Fin 8).val : ℝ) * Real.pi / 8 = Real.pi / 8 := by
      have : ((1 : Fin 8).val : ℝ) = 1 := by simp
      rw [this]; ring
    have h2 : ((1 : Fin 8).val : ℤ) = 1 := by simp
    simp only [h1, h2, sin_sq_pi_div_8]
  have hw7 : geometricWeight (7 : Fin 8) = (2 - Real.sqrt 2) / 4 * phi ^ (-7 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (7 : Fin 8).val ≠ 0)]
    have h1 : ((7 : Fin 8).val : ℝ) * Real.pi / 8 = 7 * Real.pi / 8 := by
      have : ((7 : Fin 8).val : ℝ) = 7 := by simp
      rw [this]
    have h2 : ((7 : Fin 8).val : ℤ) = 7 := by simp
    simp only [h1, h2, sin_sq_7pi_div_8]

  have hw2 : geometricWeight (2 : Fin 8) = (1/2 : ℝ) * phi ^ (-2 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (2 : Fin 8).val ≠ 0)]
    have h1 : ((2 : Fin 8).val : ℝ) * Real.pi / 8 = Real.pi / 4 := by
      have : ((2 : Fin 8).val : ℝ) = 2 := by simp
      rw [this]; ring
    have h2 : ((2 : Fin 8).val : ℤ) = 2 := by simp
    simp only [h1, h2, sin_sq_pi_div_4]
  have hw6 : geometricWeight (6 : Fin 8) = (1/2 : ℝ) * phi ^ (-6 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (6 : Fin 8).val ≠ 0)]
    have h1 : ((6 : Fin 8).val : ℝ) * Real.pi / 8 = 6 * Real.pi / 8 := by
      have : ((6 : Fin 8).val : ℝ) = 6 := by simp
      rw [this]
    have h2 : ((6 : Fin 8).val : ℤ) = 6 := by simp
    simp only [h1, h2, sin_sq_6pi_div_8]

  have hw3 : geometricWeight (3 : Fin 8) = (2 + Real.sqrt 2) / 4 * phi ^ (-3 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (3 : Fin 8).val ≠ 0)]
    have h1 : ((3 : Fin 8).val : ℝ) * Real.pi / 8 = 3 * Real.pi / 8 := by
      have : ((3 : Fin 8).val : ℝ) = 3 := by simp
      rw [this]
    have h2 : ((3 : Fin 8).val : ℤ) = 3 := by simp
    simp only [h1, h2, sin_sq_3pi_div_8]
  have hw5 : geometricWeight (5 : Fin 8) = (2 + Real.sqrt 2) / 4 * phi ^ (-5 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (5 : Fin 8).val ≠ 0)]
    have h1 : ((5 : Fin 8).val : ℝ) * Real.pi / 8 = 5 * Real.pi / 8 := by
      have : ((5 : Fin 8).val : ℝ) = 5 := by simp
      rw [this]
    have h2 : ((5 : Fin 8).val : ℤ) = 5 := by simp
    simp only [h1, h2, sin_sq_5pi_div_8]

  have hw4 : geometricWeight (4 : Fin 8) = phi ^ (-4 : ℤ) := by
    unfold geometricWeight
    rw [if_neg (by decide : (4 : Fin 8).val ≠ 0)]
    have h1 : ((4 : Fin 8).val : ℝ) * Real.pi / 8 = Real.pi / 2 := by
      have : ((4 : Fin 8).val : ℝ) = 4 := by simp
      rw [this]; ring
    have h2 : ((4 : Fin 8).val : ℤ) = 4 := by simp
    simp only [h1, h2, sin_sq_pi_div_2, one_mul]

  have hD1 : phi^2 - 2 * phi * Real.cos (1 * Real.pi / 4) + 1 = 2 + (1 - Real.sqrt 2) * phi := by

    rw [hcos1, phi_sq_eq]
    ring
  have hD2 : phi^2 - 2 * phi * Real.cos (2 * Real.pi / 4) + 1 = phi + 2 := by
    rw [hcos2, phi_sq_eq]
    ring
  have hD3 : phi^2 - 2 * phi * Real.cos (3 * Real.pi / 4) + 1 = 2 + (1 + Real.sqrt 2) * phi := by
    rw [hcos3, phi_sq_eq]
    ring
  have hD4 : phi^2 - 2 * phi * Real.cos (4 * Real.pi / 4) + 1 = 3 * phi + 2 := by
    rw [hcos4, phi_sq_eq]
    ring

  have hD5 : phi^2 - 2 * phi * Real.cos (5 * Real.pi / 4) + 1 = 2 + (1 + Real.sqrt 2) * phi := by
    rw [hcos5, phi_sq_eq]
    ring
  have hD6 : phi^2 - 2 * phi * Real.cos (6 * Real.pi / 4) + 1 = phi + 2 := by
    rw [hcos6, phi_sq_eq]
    ring
  have hD7 : phi^2 - 2 * phi * Real.cos (7 * Real.pi / 4) + 1 = 2 + (1 - Real.sqrt 2) * phi := by
    rw [hcos7, phi_sq_eq]
    ring

  have pair17 : phi^(-1 : ℤ) + phi^(-7 : ℤ) = 2 * (7 * phi - 11) := by
    rw [phi_neg1, phi_neg7]; ring
  have pair26 : phi^(-2 : ℤ) + phi^(-6 : ℤ) = 3 * (5 - 3 * phi) := by
    rw [phi_neg2, phi_neg6]; ring
  have pair35 : phi^(-3 : ℤ) + phi^(-5 : ℤ) = 7 * phi - 11 := by
    rw [phi_neg3, phi_neg5]; ring

  rw [hA1, hA2, hA3, hA4, hA5, hA6, hA7,
      hw1, hw2, hw3, hw4, hw5, hw6, hw7]

  have hc1 : ((1 : Fin 8).val : ℝ) = 1 := by simp
  have hc2 : ((2 : Fin 8).val : ℝ) = 2 := by simp
  have hc3 : ((3 : Fin 8).val : ℝ) = 3 := by simp
  have hc4 : ((4 : Fin 8).val : ℝ) = 4 := by simp
  have hc5 : ((5 : Fin 8).val : ℝ) = 5 := by simp
  have hc6 : ((6 : Fin 8).val : ℝ) = 6 := by simp
  have hc7 : ((7 : Fin 8).val : ℝ) = 7 := by simp
  rw [show ((1 : Fin 8).val : ℝ) * Real.pi / 4 = 1 * Real.pi / 4 by rw [hc1],
      show ((2 : Fin 8).val : ℝ) * Real.pi / 4 = 2 * Real.pi / 4 by rw [hc2],
      show ((3 : Fin 8).val : ℝ) * Real.pi / 4 = 3 * Real.pi / 4 by rw [hc3],
      show ((4 : Fin 8).val : ℝ) * Real.pi / 4 = 4 * Real.pi / 4 by rw [hc4],
      show ((5 : Fin 8).val : ℝ) * Real.pi / 4 = 5 * Real.pi / 4 by rw [hc5],
      show ((6 : Fin 8).val : ℝ) * Real.pi / 4 = 6 * Real.pi / 4 by rw [hc6],
      show ((7 : Fin 8).val : ℝ) * Real.pi / 4 = 7 * Real.pi / 4 by rw [hc7]]
  rw [hD1, hD2, hD3, hD4, hD5, hD6, hD7]

  unfold projection_sum
  have hD1ne : (2 + (1 - Real.sqrt 2) * phi) ≠ 0 := ne_of_gt denom1_pos
  have hD2ne : (phi + 2) ≠ 0 := ne_of_gt denom2_pos
  have hD3ne : (2 + (1 + Real.sqrt 2) * phi) ≠ 0 := ne_of_gt denom3_pos
  have hD4ne : (3 * phi + 2) ≠ 0 := ne_of_gt denom4_pos

  rw [phi_neg1, phi_neg2, phi_neg3, phi_neg4, phi_neg5, phi_neg6, phi_neg7]
  field_simp
  ring

theorem w8_projection_equality :
    w8_projected = RecognitionPhysics.Derivation.Constants.w8_from_eight_tick := by

  rw [w8_projected_expanded]

  rw [phi16_sub_one_factored]

  rw [w8_dft_candidate_eq_projection_sum]

  have hphi8_sub_pos : phi^8 - 1 > 0 := by
    have h := phi8_fibonacci
    have := one_lt_phi
    nlinarith
  have hphi8_sub_ne : phi^8 - 1 ≠ 0 := ne_of_gt hphi8_sub_pos
  have hphi8_add_ne : phi^8 + 1 ≠ 0 := ne_of_gt denom5_pos
  have h8_ne : (8 : ℝ) ≠ 0 := by norm_num

  have h_simp : 64 * ((phi^8 - 1)^2 / 8 * projection_sum) * phi / ((phi^8 - 1) * (phi^8 + 1)) =
                8 * (phi^8 - 1) * projection_sum * phi / (phi^8 + 1) := by
    field_simp [hphi8_sub_ne, hphi8_add_ne, h8_ne]
    ring

  rw [h_simp]

  rw [w8_projection_polynomial_identity]

  unfold RecognitionPhysics.Derivation.Constants.w8_from_eight_tick
  rfl

end ProjectionEquality
end GapWeight
end Constants
end RecognitionPhysics.Derivation
