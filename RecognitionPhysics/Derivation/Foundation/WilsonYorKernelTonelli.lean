import RecognitionPhysics.Derivation.Foundation.WilsonYorRadialKernelFactor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorKernelTonelli

open MeasureTheory Real Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound
open RecognitionPhysics.Derivation.Foundation.WilsonYorRadialKernelFactor
noncomputable section

private lemma integrableOn_gaussian_mul_sinh {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => exp (-(x ^ 2) / (2 * t)) * sinh x) (Ioi 0) := by
  have hgauss : IntegrableOn (fun x : ℝ => exp (-(1 / (4 * t)) * x ^ 2)) (Ioi 0) := by
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < (1 / (4 * t) : ℝ))).integrableOn
  have hmajor : IntegrableOn
      (fun x : ℝ => exp t * exp (-(1 / (4 * t)) * x ^ 2)) (Ioi 0) :=
    hgauss.const_mul (exp t)
  refine hmajor.mono' ?_ ?_
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := hx.le
    have hs : sinh x ≤ exp x := by
      rw [sinh_eq]
      nlinarith [exp_pos x, exp_pos (-x)]
    have harg : -(x ^ 2) / (2 * t) + x ≤ t - (1 / (4 * t)) * x ^ 2 := by
      have hsq : 0 ≤ (x - 2 * t) ^ 2 := sq_nonneg (x - 2 * t)
      field_simp
      nlinarith
    have he : exp (-(x ^ 2) / (2 * t) + x) ≤
        exp (t - (1 / (4 * t)) * x ^ 2) := exp_le_exp.mpr harg
    have hnon : 0 ≤ exp (-(x ^ 2) / (2 * t)) := (exp_pos _).le
    have hsin : 0 ≤ sinh x := sinh_nonneg_iff.mpr hx0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnon hsin)]
    calc
      exp (-(x ^ 2) / (2 * t)) * sinh x ≤
          exp (-(x ^ 2) / (2 * t)) * exp x :=
        mul_le_mul_of_nonneg_left hs hnon
      _ = exp (-(x ^ 2) / (2 * t) + x) := by rw [← exp_add]
      _ ≤ exp (t - (1 / (4 * t)) * x ^ 2) := he
      _ = exp t * exp (-(1 / (4 * t)) * x ^ 2) := by
        rw [exp_sub, div_eq_mul_inv, ← exp_neg]
        ring

private lemma radial_exp_integral {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ r in Ioi (0 : ℝ), exp (-a * r) * exp (-c * r)) = 1 / (a + c) := by
  have hac : 0 < a + c := by linarith
  have h := integral_exp_mul_Ioi (a := -(a + c)) (by linarith) (0 : ℝ)
  rw [show -(a + c) * (0 : ℝ) = 0 by ring, exp_zero, neg_div] at h
  convert h using 1
  · congr 1
    funext r
    rw [← exp_add]
    congr 1
    ring
  · simp [neg_inv]

private def yorRadialIntegrand (a t : ℝ) (p : ℝ × ℝ) : ℝ :=
  exp (-a * p.1) * yorKernel p.1 t p.2

private lemma integrable_yorRadialIntegrand {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Integrable (yorRadialIntegrand a t) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hβ : Integrable (fun r : ℝ => exp (-a * r)) μ := by
    simpa [μ] using (integrableOn_exp_mul_Ioi (by linarith : (-a : ℝ) < 0) (0 : ℝ))
  have hx : Integrable (fun x : ℝ => exp (-(x ^ 2) / (2 * t)) * sinh x) μ := by
    simpa [μ] using integrableOn_gaussian_mul_sinh ht
  have hsep : Integrable
      (fun p : ℝ × ℝ => exp (-a * p.1) *
        (exp (-(p.2 ^ 2) / (2 * t)) * sinh p.2)) (μ.prod μ) := by
    exact hβ.op_fst_snd continuous_mul ⟨1, by intro x y; simp [norm_mul]⟩ hx
  refine hsep.mono' ?_ ?_
  · unfold yorRadialIntegrand yorKernel
    fun_prop
  · have hmem : ∀ᵐ p ∂μ.prod μ, p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      change ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ))), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    have hp1 : 0 ≤ p.1 := hp.1.le
    have hp2 : 0 ≤ p.2 := hp.2.le
    have hcosh : 0 ≤ cosh p.2 := cosh_pos p.2 |>.le
    have hsin : |sin (Real.pi * p.2 / t)| ≤ 1 := abs_sin_le_one _
    have hmul : exp (-p.1 * cosh p.2) ≤ 1 := by
      rw [exp_le_one_iff]
      simpa [neg_mul] using (neg_nonpos.mpr (mul_nonneg hp1 hcosh))
    rw [Real.norm_eq_abs]
    simp only [yorRadialIntegrand, yorKernel, abs_mul, abs_of_pos (exp_pos _),
      abs_of_nonneg (exp_pos _).le, abs_of_nonneg (sinh_nonneg_iff.mpr hp2)]
    calc
      exp (-a * p.1) * (exp (-(p.2 ^ 2) / (2 * t)) *
          exp (-p.1 * cosh p.2) * sinh p.2 *
            |sin (Real.pi * p.2 / t)|) ≤
        exp (-a * p.1) * (exp (-(p.2 ^ 2) / (2 * t)) * sinh p.2) := by
          have hprod : exp (-p.1 * cosh p.2) * sinh p.2 *
              |sin (Real.pi * p.2 / t)| ≤ sinh p.2 := by
            calc
              exp (-p.1 * cosh p.2) * sinh p.2 *
                  |sin (Real.pi * p.2 / t)| ≤
                exp (-p.1 * cosh p.2) * sinh p.2 * 1 := by
                  exact mul_le_mul_of_nonneg_left hsin
                    (mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr hp2))
              _ = exp (-p.1 * cosh p.2) * sinh p.2 := by ring
              _ ≤ sinh p.2 := by
                simpa [mul_comm] using
                  (mul_le_of_le_one_right (sinh_nonneg_iff.mpr hp2) hmul)
          apply mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left hprod (exp_pos _).le)

theorem integral_yorKernel_radial_laplace {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ r in Ioi (0 : ℝ), (∫ x in Ioi (0 : ℝ),
      (exp (-a * r) * yorKernel r t x))) =
      (∫ x in Ioi (0 : ℝ),
        (exp (-(x ^ 2) / (2 * t)) * sinh x * sin (Real.pi * x / t) /
          (a + cosh x))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hF := integrable_yorRadialIntegrand ha ht
  have hswap := integral_integral_swap
    (f := fun r x => yorRadialIntegrand a t (r, x)) hF
  calc
    (∫ r in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
      exp (-a * r) * yorKernel r t x) =
        ∫ x in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ),
          exp (-a * r) * yorKernel r t x := by
      simpa [yorRadialIntegrand, μ] using hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hcx : 0 < cosh x := cosh_pos x
      have hinner : (∫ r in Ioi (0 : ℝ), exp (-a * r) * yorKernel r t x) =
          exp (-(x ^ 2) / (2 * t)) * sinh x * sin (Real.pi * x / t) /
            (a + cosh x) := by
        have hrad := radial_exp_integral ha hcx
        have heq : (fun r : ℝ => exp (-a * r) * yorKernel r t x) =
            (fun r => exp (-(x ^ 2) / (2 * t)) * sinh x * sin (Real.pi * x / t) *
              (exp (-a * r) * exp (-cosh x * r))) := by
          funext r
          unfold yorKernel
          rw [show -r * cosh x = -cosh x * r by ring]
          ring
        rw [heq, integral_const_mul, hrad]
        field_simp
      exact hinner

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorKernelTonelli
