import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

abbrev standardGaussian : Measure ℝ := gaussianReal 0 1

def gaussianExponential (g : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (g * (x : ℂ) - g ^ 2 / 2)

theorem standardGaussian_complexMGF (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂standardGaussian) =
      Complex.exp (z ^ 2 / 2) := by
  simpa [standardGaussian, complexMGF] using
    (complexMGF_id_gaussianReal (μ := 0) (v := 1) z)

theorem gaussianExponential_norm_sq (g : ℂ) (x : ℝ) :
    ‖gaussianExponential g x‖ ^ 2 =
      Real.exp (-2 * (g ^ 2 / 2).re) * Real.exp ((2 * g.re) * x) := by
  calc
    _ = Real.exp (2 * (g * (x : ℂ) - g ^ 2 / 2).re) := by
      simp only [gaussianExponential, Complex.norm_exp]
      exact (Real.exp_nat_mul ((g * (x : ℂ) - g ^ 2 / 2).re) 2).symm
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      simp only [Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring

theorem gaussianExponential_memLp (g : ℂ) :
    MemLp (gaussianExponential g) 2 standardGaussian := by
  have hc : Continuous (gaussianExponential g) := by
    unfold gaussianExponential
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp_rw [gaussianExponential_norm_sq]
  exact (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * g.re)).const_mul
    (Real.exp (-2 * (g ^ 2 / 2).re))

theorem gaussianExponential_inner_pointwise (g h : ℂ) (x : ℝ) :
    inner ℂ (gaussianExponential g x) (gaussianExponential h x) =
      Complex.exp (-(starRingEnd ℂ g) ^ 2 / 2 - h ^ 2 / 2) *
        Complex.exp ((starRingEnd ℂ g + h) * (x : ℂ)) := by
  simp only [gaussianExponential, RCLike.inner_apply',
    ← Complex.exp_conj, map_sub, map_mul, map_div₀, map_pow,
    Complex.conj_ofReal, Complex.conj_ofNat]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem gaussianExponential_inner_integral (g h : ℂ) :
    (∫ x, inner ℂ (gaussianExponential g x)
      (gaussianExponential h x) ∂standardGaussian) =
      Complex.exp (starRingEnd ℂ g * h) := by
  simp_rw [gaussianExponential_inner_pointwise]
  rw [integral_const_mul, standardGaussian_complexMGF, ← Complex.exp_add]
  congr 1
  ring

def gaussianVector (g : ℂ) : Lp ℂ 2 standardGaussian :=
  (gaussianExponential_memLp g).toLp (gaussianExponential g)

theorem gaussianVector_inner (g h : ℂ) :
    inner ℂ (gaussianVector g) (gaussianVector h) =
      Complex.exp (starRingEnd ℂ g * h) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (gaussianExponential g x)
        (gaussianExponential h x) ∂standardGaussian := by
      apply integral_congr_ae
      filter_upwards [(gaussianExponential_memLp g).coeFn_toLp,
        (gaussianExponential_memLp h).coeFn_toLp] with x hg hh
      change inner ℂ (gaussianVector g x) (gaussianVector h x) = _
      rw [show gaussianVector g x = gaussianExponential g x from hg,
        show gaussianVector h x = gaussianExponential h x from hh]
    _ = _ := gaussianExponential_inner_integral g h

theorem gaussianExponential_character (g : ℂ) (u x : ℝ) :
    Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) * gaussianExponential g x =
      Complex.exp (-(u : ℂ) ^ 2 / 2 + Complex.I * (u : ℂ) * g) *
        gaussianExponential (g + Complex.I * (u : ℂ)) x := by
  rw [gaussianExponential, gaussianExponential, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
