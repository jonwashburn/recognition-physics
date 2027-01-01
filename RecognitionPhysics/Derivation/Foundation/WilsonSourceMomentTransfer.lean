import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer

import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace RecognitionPhysics.Derivation.Foundation.WilsonSourceMomentTransfer

open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open scoped InnerProductSpace BigOperators
open MeasureTheory
noncomputable section

theorem real_power_response_bounds (p b t d v : ℝ)
    (hp : 0 < p) (hb : 0 < b) (ht : 0 < t) (hd : 0 < d)
    (hl : t / b ≤ d) (hu : d ≤ 1) :
    |v| ^ p ≤ |v / d| ^ p ∧
      |v / d| ^ p ≤ b ^ p * |v| ^ p * (t⁻¹) ^ p := by
  have hv : 0 ≤ |v| := abs_nonneg v
  have hdiv : |v / d| = |v| / d := by
    rw [abs_div, abs_of_pos hd]
  have hratio : |v| ≤ |v| / d := by
    apply (le_div_iff₀ hd).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hv
  have hlow : |v| ^ p ≤ (|v| / d) ^ p :=
    Real.rpow_le_rpow hv hratio hp.le
  have htd : t ≤ b * d := by
    simpa [mul_comm] using (div_le_iff₀ hb).mp hl
  have hinv : d⁻¹ ≤ b / t := by
    rw [← one_div]
    apply (div_le_div_iff₀ hd ht).2
    nlinarith
  have hpow : (d⁻¹) ^ p ≤ (b / t) ^ p :=
    Real.rpow_le_rpow (inv_nonneg.mpr hd.le) hinv hp.le
  have hvpow : 0 ≤ |v| ^ p := Real.rpow_nonneg hv p
  have hupp : |v / d| ^ p ≤ b ^ p * |v| ^ p * (t⁻¹) ^ p := by
    rw [hdiv, div_eq_mul_inv, Real.mul_rpow hv (inv_nonneg.mpr hd.le)]
    calc
      |v| ^ p * (d⁻¹) ^ p ≤ |v| ^ p * (b / t) ^ p :=
        mul_le_mul_of_nonneg_left hpow hvpow
      _ = b ^ p * |v| ^ p * (t⁻¹) ^ p := by
        rw [div_eq_mul_inv, Real.mul_rpow hb.le (inv_nonneg.mpr ht.le)]
        ring
  exact ⟨by simpa [hdiv] using hlow, hupp⟩

theorem conditional_power_pointwise (p k b t d v rho theta : ℝ)
    (hp : 0 < p) (hk : 0 ≤ k) (hb : 0 < b) (ht : 0 < t) (hd : 0 < d)
    (hl : t / b ≤ d) (hu : d ≤ 1)
    (hrlo : (1 : ℝ) / 9 ≤ rho) (hrhi : rho ≤ theta) :
    t ^ (-k) * rho * |v / d| ^ p ≤
        b ^ p * |v| ^ p * (theta * t ^ (-(p + k))) ∧
      (|v| ^ p / 9) * t ^ (p / 2) ≤
        rho * t ^ (p / 2) * |v / d| ^ p := by
  have hr : 0 ≤ rho := by linarith
  have htheta : 0 ≤ theta := hr.trans hrhi
  have h := real_power_response_bounds p b t d v hp hb ht hd hl hu
  have htk : 0 ≤ t ^ (-k) := Real.rpow_nonneg ht.le _
  have htp : 0 ≤ t ^ (p / 2) := Real.rpow_nonneg ht.le _
  have hupper : rho * |v / d| ^ p ≤
      b ^ p * |v| ^ p * (theta * (t⁻¹) ^ p) := by
    calc
      rho * |v / d| ^ p ≤ theta * |v / d| ^ p :=
        mul_le_mul_of_nonneg_right hrhi (Real.rpow_nonneg (abs_nonneg _) p)
      _ ≤ theta * (b ^ p * |v| ^ p * (t⁻¹) ^ p) :=
        mul_le_mul_of_nonneg_left h.2 htheta
      _ = b ^ p * |v| ^ p * (theta * (t⁻¹) ^ p) := by ring
  have hpneg : (t⁻¹) ^ p = t ^ (-p) :=
    (Real.rpow_neg_eq_inv_rpow t p).symm
  have hweight : t ^ (-k) * rho * |v / d| ^ p ≤
      b ^ p * |v| ^ p * (theta * t ^ (-(p + k))) := by
    calc
      t ^ (-k) * rho * |v / d| ^ p ≤
          t ^ (-k) * (b ^ p * |v| ^ p * (theta * (t⁻¹) ^ p)) :=
        by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hupper htk
      _ = b ^ p * |v| ^ p * (theta * t ^ (-(p + k))) := by
        rw [hpneg]
        calc
          t ^ (-k) * (b ^ p * |v| ^ p * (theta * t ^ (-p))) =
              b ^ p * |v| ^ p * (theta * (t ^ (-k) * t ^ (-p))) := by ring
          _ = b ^ p * |v| ^ p * (theta * t ^ (-k + (-p))) := by
            rw [← Real.rpow_add ht]
          _ = b ^ p * |v| ^ p * (theta * t ^ (-(p + k))) := by
            rw [show -k + (-p) = -(p + k) by ring]
  have hden : (1 : ℝ) / 9 * t ^ (p / 2) ≤ rho * t ^ (p / 2) :=
    mul_le_mul_of_nonneg_right hrlo htp
  have hlow : (|v| ^ p / 9) * t ^ (p / 2) ≤
      rho * t ^ (p / 2) * |v / d| ^ p := by
    have hvp : 0 ≤ |v| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    calc
      (|v| ^ p / 9) * t ^ (p / 2) =
          |v| ^ p * ((1 / 9) * t ^ (p / 2)) := by ring
      _ ≤ |v| ^ p * (rho * t ^ (p / 2)) :=
        mul_le_mul_of_nonneg_left hden hvp
      _ ≤ |v / d| ^ p * (rho * t ^ (p / 2)) :=
        mul_le_mul_of_nonneg_right h.1 (mul_nonneg hr htp)
      _ = rho * t ^ (p / 2) * |v / d| ^ p := by ring
  exact ⟨hweight, hlow⟩

theorem conditional_power_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p k b v : ℝ) (t d rho theta : Ω → ℝ)
    (hp : 0 < p) (hk : 0 ≤ k) (hb : 0 < b)
    (ht : ∀ x, 0 < t x) (hd : ∀ x, 0 < d x)
    (hl : ∀ x, t x / b ≤ d x) (hu : ∀ x, d x ≤ 1)
    (hrlo : ∀ x, (1 : ℝ) / 9 ≤ rho x)
    (hrhi : ∀ x, rho x ≤ theta x)
    (hiu : Integrable (fun x => (t x) ^ (-k) * rho x *
      |v / d x| ^ p) μ)
    (hiw : Integrable (fun x => rho x * (t x) ^ (p / 2) *
      |v / d x| ^ p) μ)
    (hiq : Integrable (fun x => theta x * (t x) ^ (-(p + k))) μ)
    (him : Integrable (fun x => (t x) ^ (p / 2)) μ)
    (hm : 0 < ∫ x, (t x) ^ (p / 2) ∂μ) :
    (∫ x, (t x) ^ (-k) * rho x * |v / d x| ^ p ∂μ) ≤
      (9 * b ^ p * (∫ x, theta x * (t x) ^ (-(p + k)) ∂μ) /
        (∫ x, (t x) ^ (p / 2) ∂μ)) *
        (∫ x, rho x * (t x) ^ (p / 2) * |v / d x| ^ p ∂μ) := by
  have hpw x := conditional_power_pointwise p k b (t x) (d x) v
    (rho x) (theta x) hp hk hb (ht x) (hd x) (hl x) (hu x)
    (hrlo x) (hrhi x)
  have hupper := integral_mono hiu
    (hiq.const_mul (b ^ p * |v| ^ p)) (fun x => (hpw x).1)
  have hlower := integral_mono (him.const_mul (|v| ^ p / 9)) hiw
    (fun x => (hpw x).2)
  rw [integral_const_mul] at hupper hlower
  have hq : 0 ≤ ∫ x, theta x * (t x) ^ (-(p + k)) ∂μ := by
    apply integral_nonneg
    intro x
    have htheta : 0 ≤ theta x := by linarith [hrlo x, hrhi x]
    exact mul_nonneg htheta (Real.rpow_nonneg (ht x).le _)
  have hc : 0 ≤ 9 * b ^ p *
      (∫ x, theta x * (t x) ^ (-(p + k)) ∂μ) /
        (∫ x, (t x) ^ (p / 2) ∂μ) := by
    apply div_nonneg
    · positivity
    · exact hm.le
  have hmul := mul_le_mul_of_nonneg_left hlower hc
  have he :
      (9 * b ^ p * (∫ x, theta x * (t x) ^ (-(p + k)) ∂μ) /
        (∫ x, (t x) ^ (p / 2) ∂μ)) *
        ((|v| ^ p / 9) * (∫ x, (t x) ^ (p / 2) ∂μ)) =
      (b ^ p * |v| ^ p) *
        (∫ x, theta x * (t x) ^ (-(p + k)) ∂μ) := by
    field_simp [ne_of_gt hm] <;> ring
  rw [he] at hmul
  exact hupper.trans hmul

theorem native_conditional_power_transfer {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (μ : Measure Ω) (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (z h : E)
    (p k b : ℝ) (t rho theta : Ω → ℝ) (hp : 0 < p) (hk : 0 ≤ k)
    (hb : 0 < b) (ht : ∀ x, 0 < t x) (htb : ∀ x, t x ≤ b)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x)
    (hrlo : ∀ x, (1 : ℝ) / 9 ≤ rho x)
    (hrhi : ∀ x, rho x ≤ theta x)
    (hiu : Integrable (fun x => (t x) ^ (-k) * rho x *
      |nativeResponse A hA z h b (t x) (ht x) hdom| ^ p) μ)
    (hiw : Integrable (fun x => rho x * (t x) ^ (p / 2) *
      |nativeResponse A hA z h b (t x) (ht x) hdom| ^ p) μ)
    (hiq : Integrable (fun x => theta x * (t x) ^ (-(p + k))) μ)
    (him : Integrable (fun x => (t x) ^ (p / 2)) μ)
    (hm : 0 < ∫ x, (t x) ^ (p / 2) ∂μ) :
    (∫ x, (t x) ^ (-k) * rho x *
      |nativeResponse A hA z h b (t x) (ht x) hdom| ^ p ∂μ) ≤
      (9 * b ^ p * (∫ x, theta x * (t x) ^ (-(p + k)) ∂μ) /
        (∫ x, (t x) ^ (p / 2) ∂μ)) *
        (∫ x, rho x * (t x) ^ (p / 2) *
          |nativeResponse A hA z h b (t x) (ht x) hdom| ^ p ∂μ) := by
  let v := ⟪z, inverse A hA h⟫_ℝ
  let d := fun x => denominator b (t x) ⟪z, inverse A hA z⟫_ℝ
  have hr := inverse_coordinate_bounds A hA z b hdom
  have hd x := denominator_bounds b (t x) _ hb (ht x) (htb x) hr.1 hr.2
  have he x : nativeResponse A hA z h b (t x) (ht x) hdom = v / d x :=
    (native_diagonal_response A hA z h b (t x) hb (ht x) (htb x) hdom).2.2
  simp_rw [he] at hiu hiw ⊢
  exact conditional_power_transfer μ p k b v t d rho theta hp hk hb ht
    (fun x => (hd x).1) (fun x => (hd x).2.1) (fun x => (hd x).2.2)
    hrlo hrhi hiu hiw hiq him hm

end
end RecognitionPhysics.Derivation.Foundation.WilsonSourceMomentTransfer
