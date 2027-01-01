import RecognitionPhysics.Derivation.Foundation.NativePhotonGreenIntegrability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonChargeParseval

open MeasureTheory NativePhotonDispersion NativePhotonMomentumMeasure
open NativePhotonGreenIntegrability
open scoped BigOperators ENNReal ComplexConjugate
noncomputable section

def character (x : LatticeSite) (k : Momentum) : ℂ :=
  Complex.exp (Complex.I * (∑ a : Fin 3, (x a : ℝ) * k a : ℝ))

theorem character_norm (x : LatticeSite) (k : Momentum) : ‖character x k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem character_eq_prod (x : LatticeSite) (k : Momentum) :
    character x k = ∏ a : Fin 3, Complex.exp ((x a : ℂ) * Complex.I * (k a : ℂ)) := by
  rw [← Complex.exp_sum]
  unfold character
  congr 1
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem angle_character_integral (n : ℤ) :
    (∫ t : ℝ, Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) ∂angleMeasure) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [if_neg hn, angleMeasure_eq, integral_smul_measure]
  have hint : (∫ t in (-Real.pi)..Real.pi,
      Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) = 0 := by
    rw [integral_exp_mul_complex
      (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero)]
    have he : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((n : ℂ) * Complex.I * (-Real.pi : ℂ)) := by
      calc
        _ = Complex.exp ((n : ℂ) * Complex.I * (-Real.pi : ℂ) +
            (n : ℂ) * (2 * Real.pi * Complex.I)) := by congr 1; ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_neg, he, sub_self, zero_div]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hint
  rw [hint, smul_zero]

theorem character_integral (x : LatticeSite) :
    (∫ k : Momentum, character x k ∂momentumMeasure) = if x = 0 then 1 else 0 := by
  simp_rw [character_eq_prod]
  rw [momentumMeasure]
  rw [integral_fintype_prod_eq_prod (fun a : Fin 3 =>
    fun t : ℝ => Complex.exp ((x a : ℂ) * Complex.I * (t : ℂ)))]
  simp_rw [angle_character_integral]
  classical
  by_cases hx : x = 0
  · subst x
    simp
  · rw [if_neg hx]
    have he : ∃ a, x a ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨a, ha⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [if_neg ha]

@[fun_prop] theorem character_continuous (x : LatticeSite) : Continuous (character x) := by
  unfold character
  fun_prop

theorem character_integrable (x : LatticeSite) : Integrable (character x) momentumMeasure := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (character_continuous x).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => le_of_eq (character_norm x k)

theorem character_add (x y : LatticeSite) (k : Momentum) :
    character (x + y) k = character x k * character y k := by
  simp only [character, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem character_neg (x : LatticeSite) (k : Momentum) :
    character (-x) k = star (character x k) := by
  simp only [character, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg, mul_neg]
  change Complex.exp (-(Complex.I * _)) = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem character_pair (x y : LatticeSite) (k : Momentum) :
    star (character x k) * character y k = character (y - x) k := by
  rw [sub_eq_add_neg, character_add, character_neg, mul_comm]

theorem character_orthogonality (x y : LatticeSite) :
    (∫ k : Momentum, star (character x k) * character y k ∂momentumMeasure) =
      if x = y then 1 else 0 := by
  simp_rw [character_pair]
  rw [character_integral]
  simp only [sub_eq_zero, eq_comm]

theorem charge_fourier_eq_sum (q : Charge) (k : Momentum) :
    chargeFourier q k = ∑ x ∈ q.support, (q x : ℂ) * character x k := rfl

theorem finite_character_gram (s : Finset LatticeSite) (c : LatticeSite → ℂ) :
    (∫ k : Momentum,
      star (∑ x ∈ s, c x * character x k) * (∑ y ∈ s, c y * character y k)
        ∂momentumMeasure) = ∑ x ∈ s, star (c x) * c x := by
  classical
  have hi (x y : LatticeSite) :
      Integrable (fun k : Momentum =>
        (star (c x) * c y) * character (y - x) k) momentumMeasure :=
    (character_integrable (y-x)).const_mul _
  have hp (k : Momentum) :
      star (∑ x ∈ s, c x * character x k) * (∑ y ∈ s, c y * character y k) =
        ∑ x ∈ s, ∑ y ∈ s, (star (c x) * c y) * character (y - x) k := by
    simp only [star_sum, star_mul']
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← character_pair]
    ring
  simp_rw [hp]
  rw [integral_finset_sum s (fun x hx => integrable_finset_sum s (fun y hy => hi x y))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_finset_sum s (fun y hy => hi x y)]
  simp_rw [integral_const_mul, character_integral]
  simp [sub_eq_zero, hx]

theorem finite_character_parseval (s : Finset LatticeSite) (c : LatticeSite → ℂ) :
    (∫ k : Momentum, ‖∑ x ∈ s, c x * character x k‖ ^ 2 ∂momentumMeasure) =
      ∑ x ∈ s, ‖c x‖ ^ 2 := by
  have hn (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  have h := finite_character_gram s c
  simp_rw [hn] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem chargeFourier_parseval (q : Charge) :
    (∫ k : Momentum, ‖chargeFourier q k‖ ^ 2 ∂momentumMeasure) =
      ∑ x ∈ q.support, (q x) ^ 2 := by
  simp_rw [charge_fourier_eq_sum]
  rw [finite_character_parseval]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem chargeFourier_sq_integrable (q : Charge) :
    Integrable (fun k => ‖chargeFourier q k‖ ^ 2) momentumMeasure := by
  apply (integrable_const (chargeL1 q ^ 2)).mono'
  · exact ((chargeFourier_continuous q).norm.pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) (chargeL1_nonneg q)).mpr
        (chargeFourier_norm_le q k)

theorem coulomb_density_integrable {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) :
    Integrable (fun k => (aE / 2) * ‖chargeFourier q k‖ ^ 2 *
      (latticeSymbol k)⁻¹) momentumMeasure := by
  apply (inverse_symbol_integrable.const_mul ((aE / 2) * chargeL1 q ^ 2)).mono'
  · exact (((chargeFourier_continuous q).norm.pow 2).aestronglyMeasurable.const_mul _).mul
      latticeSymbol_continuous.measurable.inv.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (inv_nonneg.mpr (latticeSymbol_nonneg k))) ]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (latticeSymbol_nonneg k))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sq_le_sq₀ (norm_nonneg _) (chargeL1_nonneg q)).mpr
        (chargeFourier_norm_le q k)

theorem selfEnergy_parseval_floor {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) :
    (aE / 24) * (∑ x ∈ q.support, (q x) ^ 2) ≤ selfEnergy ha q := by
  rw [selfEnergy_integral]
  have hm := NativePhotonUnitEdgeProfile.oneMomentum_preserves.integral_comp'
    (fun k : Momentum => (aE / 2) * ‖chargeFourier q k‖ ^ 2 * (latticeSymbol k)⁻¹)
  change (∫ k : Fin 1 → Momentum,
    (aE / 2) * ‖chargeFourier q (k 0)‖ ^ 2 * (latticeSymbol (k 0))⁻¹
      ∂sectorMeasure 1) = _ at hm
  rw [hm]
  rw [← chargeFourier_parseval q, ← integral_const_mul]
  apply integral_mono_ae ((chargeFourier_sq_integrable q).const_mul _)
    (coulomb_density_integrable ha q)
  filter_upwards [NativePhotonUnitEdgeProfile.latticeSymbol_ae_pos] with k hk
  have hl := latticeSymbol_le_twelve k
  have hi : (1 / 12 : ℝ) ≤ (latticeSymbol k)⁻¹ := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le hk hl
  have hscaled := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (by positivity : 0 ≤ aE / 2) (sq_nonneg ‖chargeFourier q k‖))
  convert hscaled using 1 <;> ring

theorem integral_charge_sq_ge_one (q : Charge) (hq : q ≠ 0)
    (hint : ∀ x : LatticeSite, ∃ n : ℤ, q x = n) :
    1 ≤ ∑ x ∈ q.support, (q x) ^ 2 := by
  have he : ∃ x, q x ≠ 0 := by
    by_contra! h
    apply hq
    ext x
    exact h x
  obtain ⟨x, hx⟩ := he
  obtain ⟨n, hn⟩ := hint x
  have hn0 : n ≠ 0 := by
    intro hz
    apply hx
    rw [hn, hz, Int.cast_zero]
  have hs : (1 : ℝ) ≤ (q x) ^ 2 := by
    rw [hn]
    rcases lt_or_gt_of_ne hn0 with hnlt | hngt
    · have hn1 : n ≤ -1 := by omega
      have hn1' : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
      nlinarith
    · have hn1 : 1 ≤ n := by omega
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
  exact hs.trans (Finset.single_le_sum (fun y hy => sq_nonneg (q y))
    (Finsupp.mem_support_iff.mpr hx))

theorem selfEnergy_integral_charge_gap {aE : ℝ} (ha : 0 ≤ aE)
    (q : Charge) (hq : q ≠ 0)
    (hint : ∀ x : LatticeSite, ∃ n : ℤ, q x = n) :
    aE / 24 ≤ selfEnergy ha q := by
  have h := mul_le_mul_of_nonneg_left (integral_charge_sq_ge_one q hq hint)
    (by positivity : 0 ≤ aE / 24)
  rw [mul_one] at h
  exact h.trans (selfEnergy_parseval_floor ha q)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonChargeParseval
