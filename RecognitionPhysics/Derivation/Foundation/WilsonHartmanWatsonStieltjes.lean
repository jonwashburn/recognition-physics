import RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonGaussianIdentity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonStieltjes

open MeasureTheory Real
noncomputable section

private theorem complex_gaussian_integrand_eq {t : ℝ} (ht : 0 < t) (n : ℤ) (x : ℝ) :
    Complex.exp
        (-(1 / (2 * t) : ℂ) * (x : ℂ) ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * (x : ℂ)) =
      Complex.exp (-((x : ℂ) ^ 2) / (2 * t) + (n : ℂ) * x) *
        Complex.exp ((Real.pi * x / t : ℝ) * Complex.I) := by
  have harg :
      (-(1 / (2 * t) : ℂ) * (x : ℂ) ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * (x : ℂ)) =
        (-((x : ℂ) ^ 2) / (2 * t) + (n : ℂ) * x) +
          ((Real.pi * x / t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add]

private theorem complex_gaussian_integrand_eq_norm_form {t : ℝ} (ht : 0 < t) (n : ℤ) (x : ℝ) :
    Complex.exp
        (-(1 / (2 * t) : ℂ) * (x : ℂ) ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * (x : ℂ)) =
      Complex.exp
        (-(1 / (2 * t) : ℂ) * ‖x‖ ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * inner ℝ (1 : ℝ) x) := by
  have harg :
      (-(1 / (2 * t) : ℂ) * (x : ℂ) ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * (x : ℂ)) =
        (-(1 / (2 * t) : ℂ) * ‖x‖ ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * inner ℝ (1 : ℝ) x) := by
    have habs : ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
      norm_cast
      exact sq_abs x
    have hi : ((x * starRingEnd ℝ (1 : ℝ) : ℝ) : ℂ) = (x : ℂ) := by
      simp
    simp only [Real.norm_eq_abs, RCLike.inner_apply]
    rw [habs, hi]
  rw [harg]

private theorem complex_gaussian_integral_value {t : ℝ} (ht : 0 < t) (n : ℤ) :
    (∫ x : ℝ, Complex.exp
        (-(1 / (2 * t) : ℂ) * ‖x‖ ^ 2 +
          ((n : ℂ) + (Real.pi / t) * Complex.I) * inner ℝ (1 : ℝ) x)) =
      (Real.sqrt (2 * Real.pi * t) : ℂ) *
        Complex.exp (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ) *
        Complex.exp (((n : ℝ) * Real.pi : ℝ) * Complex.I) := by
  have hformula :=
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (V := ℝ) (b := (1 / (2 * t) : ℂ))
      (c := (n : ℂ) + (Real.pi / t) * Complex.I) (w := (1 : ℝ)) (by
        simp
        positivity)
  rw [hformula]
  rw [show (Module.finrank ℝ ℝ / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
  have hcpow :
      (Real.pi / (1 / (2 * t)) : ℂ) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi * t) : ℂ) := by
    have hbase : 0 ≤ 2 * Real.pi * t := by positivity
    have hbaseeq : (Real.pi / (1 / (2 * t)) : ℂ) =
        (2 * Real.pi * t : ℝ) := by
      push_cast
      field_simp [ne_of_gt ht]
    rw [hbaseeq]
    simpa [Real.sqrt_eq_rpow] using
      (Complex.ofReal_cpow hbase (1 / 2 : ℝ)).symm
  rw [hcpow]
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexparg :
      ((↑n + ↑Real.pi / ↑t * Complex.I) ^ 2 * ↑‖(1 : ℝ)‖ ^ 2 /
          (4 * (1 / (2 * ↑t)))) =
        (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ) +
          (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    simp only [norm_one]
    push_cast
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexparg, Complex.exp_add]
  ring

theorem gaussian_sine_integer_integral {t : ℝ} (ht : 0 < t) (n : ℤ) :
    (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
      Real.exp (n * x) * Real.sin (Real.pi * x / t)) = 0 := by
  let g : ℝ → ℂ := fun x =>
    Complex.exp
      (-(1 / (2 * t) : ℂ) * ‖x‖ ^ 2 +
        ((n : ℂ) + (Real.pi / t) * Complex.I) * inner ℝ (1 : ℝ) x)
  have hgint : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℝ) (b := (1 / (2 * t) : ℂ))
      (c := (n : ℂ) + (Real.pi / t) * Complex.I) (w := (1 : ℝ)) (by
        simp
        positivity)
    exact h
  have him :
      (∫ x : ℝ, (g x).im) = (∫ x : ℝ, g x).im := integral_im hgint
  have hvalue : (∫ x : ℝ, g x) =
      (Real.sqrt (2 * Real.pi * t) : ℂ) *
        Complex.exp (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ) *
        Complex.exp (((n : ℝ) * Real.pi : ℝ) * Complex.I) := by
    exact complex_gaussian_integral_value ht n
  have himzero : (∫ x : ℝ, (g x).im) = 0 := by
    rw [him, hvalue]
    have hphase :
        (Complex.exp (((n : ℝ) * Real.pi : ℝ) * Complex.I)).im = 0 := by
      rw [Complex.exp_ofReal_mul_I_im]
      simpa [mul_comm] using Real.sin_int_mul_pi n
    have hreal :
        ((Real.sqrt (2 * Real.pi * t) : ℂ) *
          Complex.exp (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ)).im = 0 := by
      rw [Complex.mul_im]
      have hE :
          (Complex.exp (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ)).im = 0 := by
        rw [Complex.exp_im]
        have hz :
            (((n : ℝ) ^ 2 * t / 2 - Real.pi ^ 2 / (2 * t) : ℝ) : ℂ).im = 0 := by
          norm_num [pow_two, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.div_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im] <;>
            field_simp [ne_of_gt ht] <;> ring
        rw [hz]
        simp
      rw [hE]
      simp
    rw [Complex.mul_im, hphase, hreal]
    ring
  have hpoint : ∀ x : ℝ,
      (g x).im = Real.exp (-(x ^ 2) / (2 * t)) *
        Real.exp (n * x) * Real.sin (Real.pi * x / t) := by
    intro x
    dsimp [g]
    have habs : ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
      norm_cast
      exact sq_abs x
    have hi : ((x * starRingEnd ℝ (1 : ℝ) : ℝ) : ℂ) = (x : ℂ) := by
      simp
    rw [habs, hi]
    rw [show (-(1 / (2 * t) : ℂ) * (x : ℂ) ^ 2 +
        ((n : ℂ) + (Real.pi / t) * Complex.I) * (x : ℂ)) =
        (((-(x ^ 2) / (2 * t) + n * x : ℝ) : ℂ) +
          ((Real.pi * x / t : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring]
    have hre :
        (((-(x ^ 2) / (2 * t) + n * x : ℝ) : ℂ) +
          ((Real.pi * x / t : ℝ) : ℂ) * Complex.I).re =
          (-(x ^ 2) / (2 * t) + n * x : ℝ) := by
      norm_num [pow_two, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] <;>
        field_simp [ne_of_gt ht] <;> ring
    have him :
        (((-(x ^ 2) / (2 * t) + n * x : ℝ) : ℂ) +
          ((Real.pi * x / t : ℝ) : ℂ) * Complex.I).im =
          (Real.pi * x / t : ℝ) := by
      norm_num [pow_two, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] <;>
        field_simp [ne_of_gt ht] <;> ring
    rw [Complex.exp_im, hre, him, ← Real.exp_add]
  rw [← himzero]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (hpoint x).symm

end
end RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonStieltjes
