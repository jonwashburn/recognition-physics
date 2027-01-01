import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianEmbedding

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianMoments

open MeasureTheory ProbabilityTheory
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped InnerProductSpace

theorem gaussian_exp_interior (z : ℂ) :
    z.re ∈ interior (integrableExpSet (fun x : ℝ => x) standardGaussian) := by
  simp [standardGaussian]

theorem gaussian_power_exp_integrable (z : ℂ) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (z * x)) standardGaussian :=
  integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (gaussian_exp_interior z) n

theorem gaussian_first_moment (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (z * x) ∂standardGaussian) =
      z * Complex.exp (z ^ 2 / 2) := by
  have hm := hasDerivAt_complexMGF (gaussian_exp_interior z)
  have hf : complexMGF (fun x : ℝ => x) standardGaussian =
      fun z : ℂ => Complex.exp (z ^ 2 / 2) := by
    funext w
    exact standardGaussian_complexMGF w
  rw [hf] at hm
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (w ^ 2 / 2))
      (z * Complex.exp (z ^ 2 / 2)) z := by
    convert (((hasDerivAt_id z).pow 2).div_const 2).cexp using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  exact hm.unique hd

theorem gaussian_second_moment (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (z * x) ∂standardGaussian) =
      (1 + z ^ 2) * Complex.exp (z ^ 2 / 2) := by
  have hm := hasDerivAt_integral_pow_mul_exp (gaussian_exp_interior z) 1
  simp only [pow_one] at hm
  have hf : (fun w : ℂ => ∫ x : ℝ, (x : ℂ) * Complex.exp (w * x)
      ∂standardGaussian) = fun w : ℂ => w * Complex.exp (w ^ 2 / 2) :=
    funext gaussian_first_moment
  rw [hf] at hm
  have hd : HasDerivAt (fun w : ℂ => w * Complex.exp (w ^ 2 / 2))
      ((1 + z ^ 2) * Complex.exp (z ^ 2 / 2)) z := by
    convert (hasDerivAt_id z).mul
      (((hasDerivAt_id z).pow 2).div_const 2).cexp using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  exact hm.unique hd

theorem gaussian_polynomial_moment (z a b : ℂ) :
    (∫ x : ℝ, ((x : ℂ) ^ 2 + a * x + b) * Complex.exp (z * x)
      ∂standardGaussian) =
      (1 + z ^ 2 + a * z + b) * Complex.exp (z ^ 2 / 2) := by
  have h0 : Integrable (fun x : ℝ => Complex.exp (z * x)) standardGaussian := by
    simpa using gaussian_power_exp_integrable z 0
  have h1 : Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (z * x))
      standardGaussian := by simpa using gaussian_power_exp_integrable z 1
  have h2 := gaussian_power_exp_integrable z 2
  simp_rw [add_mul, mul_assoc]
  have h21 : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (z * x) +
      a * ((x : ℂ) * Complex.exp (z * x))) standardGaussian := h2.add (h1.const_mul a)
  rw [integral_add h21 (h0.const_mul b),
    integral_add h2 (h1.const_mul a), integral_const_mul, integral_const_mul,
    gaussian_second_moment, gaussian_first_moment, standardGaussian_complexMGF]
  ring

theorem gaussian_coordinate_memLp (a : ℂ) :
    MemLp (fun x : ℝ => (x : ℂ) * gaussianExponential a x) 2 standardGaussian := by
  have hc : Continuous (fun x : ℝ => (x : ℂ) * gaussianExponential a x) := by
    unfold gaussianExponential
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have h : Integrable (fun x : ℝ => x ^ 2 * Real.exp ((2 * a.re) * x))
      standardGaussian :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (by simp [standardGaussian]) 2
  have he : (fun x : ℝ => ‖(x : ℂ) * gaussianExponential a x‖ ^ 2) =
      fun x : ℝ => Real.exp (-2 * (a ^ 2 / 2).re) *
        (x ^ 2 * Real.exp ((2 * a.re) * x)) := by
    funext x
    rw [norm_mul, mul_pow, gaussianExponential_norm_sq,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [he]
  exact h.const_mul _

def raisedExponential (a : ℂ) (x : ℝ) : ℂ :=
  ((x : ℂ) - a) * gaussianExponential a x

theorem raisedExponential_memLp (a : ℂ) :
    MemLp (raisedExponential a) 2 standardGaussian := by
  have h := (gaussian_coordinate_memLp a).sub ((gaussianExponential_memLp a).const_mul a)
  convert h using 1
  funext x
  exact sub_mul (x : ℂ) a (gaussianExponential a x)

theorem gaussian_first_inner_moment (b a : ℂ) :
    (∫ x : ℝ, (x : ℂ) * inner ℂ (gaussianExponential b x)
      (gaussianExponential a x) ∂standardGaussian) =
      (starRingEnd ℂ b + a) * Complex.exp (starRingEnd ℂ b * a) := by
  simp_rw [gaussianExponential_inner_pointwise]
  have he : (fun x : ℝ => (x : ℂ) *
      (Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2) *
        Complex.exp ((starRingEnd ℂ b + a) * x))) =
      fun x : ℝ => Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2) *
        ((x : ℂ) * Complex.exp ((starRingEnd ℂ b + a) * x)) := by
    funext x; ring
  rw [he, integral_const_mul, gaussian_first_moment]
  calc
    _ = (starRingEnd ℂ b + a) *
        (Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2) *
          Complex.exp ((starRingEnd ℂ b + a) ^ 2 / 2)) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

theorem raisedExponential_inner_integral (b a : ℂ) :
    (∫ x : ℝ, inner ℂ (gaussianExponential b x) (raisedExponential a x)
      ∂standardGaussian) =
      starRingEnd ℂ b * Complex.exp (starRingEnd ℂ b * a) := by
  have hp (n : ℕ) : Integrable (fun x : ℝ => (x : ℂ) ^ n *
      inner ℂ (gaussianExponential b x) (gaussianExponential a x)) standardGaussian := by
    convert (gaussian_power_exp_integrable (starRingEnd ℂ b + a) n).const_mul
      (Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2)) using 1
    funext x
    rw [gaussianExponential_inner_pointwise]
    ring
  have hi : Integrable (fun x : ℝ => inner ℂ (gaussianExponential b x)
      (gaussianExponential a x)) standardGaussian := by simpa using hp 0
  have hx : Integrable (fun x : ℝ => (x : ℂ) * inner ℂ (gaussianExponential b x)
      (gaussianExponential a x)) standardGaussian := by simpa using hp 1
  have he : (fun x : ℝ => inner ℂ (gaussianExponential b x) (raisedExponential a x)) =
      fun x : ℝ => (x : ℂ) * inner ℂ (gaussianExponential b x)
        (gaussianExponential a x) - a * inner ℂ (gaussianExponential b x)
          (gaussianExponential a x) := by
    funext x
    simp only [raisedExponential, RCLike.inner_apply']
    ring
  rw [he, integral_sub hx (hi.const_mul a), integral_const_mul,
    gaussian_first_inner_moment, gaussianExponential_inner_integral]
  ring

theorem raisedExponential_gram (b a : ℂ) :
    (∫ x : ℝ, inner ℂ (raisedExponential b x) (raisedExponential a x)
      ∂standardGaussian) =
      (1 + starRingEnd ℂ b * a) * Complex.exp (starRingEnd ℂ b * a) := by
  have he : (fun x : ℝ => inner ℂ (raisedExponential b x) (raisedExponential a x)) =
      fun x : ℝ => Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2) *
        (((x : ℂ) ^ 2 + (-(starRingEnd ℂ b + a)) * x + starRingEnd ℂ b * a) *
          Complex.exp ((starRingEnd ℂ b + a) * x)) := by
    funext x
    calc
      _ = ((x : ℂ) - starRingEnd ℂ b) * ((x : ℂ) - a) *
          inner ℂ (gaussianExponential b x) (gaussianExponential a x) := by
        simp only [raisedExponential, RCLike.inner_apply', map_mul, map_sub,
          Complex.conj_ofReal]
        ring
      _ = _ := by rw [gaussianExponential_inner_pointwise]; ring
  rw [he, integral_const_mul, gaussian_polynomial_moment]
  have hp : 1 + (starRingEnd ℂ b + a) ^ 2 +
      -(starRingEnd ℂ b + a) * (starRingEnd ℂ b + a) + starRingEnd ℂ b * a =
      1 + starRingEnd ℂ b * a := by ring
  rw [hp]
  calc
    _ = (1 + starRingEnd ℂ b * a) *
        (Complex.exp (-(starRingEnd ℂ b) ^ 2 / 2 - a ^ 2 / 2) *
          Complex.exp ((starRingEnd ℂ b + a) ^ 2 / 2)) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; ring

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianMoments
