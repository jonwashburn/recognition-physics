import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianCylinderKernel

open MeasureTheory ProbabilityTheory GaussianExponentialKernel
open scoped BigOperators InnerProductSpace

def cylinderGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => standardGaussian)

def cylinderExponential {n : ℕ} (g : EuclideanSpace ℂ (Fin n))
    (x : Fin n → ℝ) : ℂ := ∏ i, gaussianExponential (g i) (x i)

theorem cylinderExponential_memLp {n : ℕ} (g : EuclideanSpace ℂ (Fin n)) :
    MemLp (cylinderExponential g) 2 (cylinderGaussian n) := by
  have hc : Continuous (cylinderExponential g) := by
    unfold cylinderExponential GaussianExponentialKernel.gaussianExponential
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi (i : Fin n) : Integrable
      (fun x => ‖gaussianExponential (g i) x‖ ^ 2) standardGaussian :=
    (memLp_two_iff_integrable_sq_norm
      (gaussianExponential_memLp (g i)).aestronglyMeasurable).mp
      (gaussianExponential_memLp (g i))
  simpa only [cylinderExponential, cylinderGaussian, norm_prod, ← Finset.prod_pow]
    using Integrable.fintype_prod hi

theorem cylinderExponential_inner_pointwise {n : ℕ}
    (g h : EuclideanSpace ℂ (Fin n)) (x : Fin n → ℝ) :
    inner ℂ (cylinderExponential g x) (cylinderExponential h x) =
      ∏ i, inner ℂ (gaussianExponential (g i) (x i))
        (gaussianExponential (h i) (x i)) := by
  simp only [cylinderExponential, RCLike.inner_apply', map_prod,
    Finset.prod_mul_distrib]

theorem cylinderExponential_inner_integral {n : ℕ}
    (g h : EuclideanSpace ℂ (Fin n)) :
    (∫ x, inner ℂ (cylinderExponential g x)
      (cylinderExponential h x) ∂cylinderGaussian n) =
      Complex.exp (inner ℂ g h) := by
  simp_rw [cylinderExponential_inner_pointwise]
  rw [cylinderGaussian]
  rw [integral_fintype_prod_eq_prod
    (fun i x => inner ℂ (gaussianExponential (g i) x) (gaussianExponential (h i) x))]
  simp_rw [gaussianExponential_inner_integral]
  rw [← Complex.exp_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply']

def cylinderVector {n : ℕ} (g : EuclideanSpace ℂ (Fin n)) :
    Lp ℂ 2 (cylinderGaussian n) :=
  (cylinderExponential_memLp g).toLp (cylinderExponential g)

theorem cylinderVector_inner {n : ℕ} (g h : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (cylinderVector g) (cylinderVector h) = Complex.exp (inner ℂ g h) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℂ (cylinderExponential g x)
        (cylinderExponential h x) ∂cylinderGaussian n := by
      apply integral_congr_ae
      filter_upwards [(cylinderExponential_memLp g).coeFn_toLp,
        (cylinderExponential_memLp h).coeFn_toLp] with x hg hh
      change inner ℂ (cylinderVector g x) (cylinderVector h x) = _
      rw [show cylinderVector g x = cylinderExponential g x from hg,
        show cylinderVector h x = cylinderExponential h x from hh]
    _ = _ := cylinderExponential_inner_integral g h

def character {n : ℕ} (u : Fin n → ℝ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, Complex.exp (Complex.I * (u i : ℂ) * (x i : ℂ))

def imaginaryLabel {n : ℕ} (u : Fin n → ℝ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => Complex.I * (u i : ℂ))

def characterAmplitude {n : ℕ} (u : Fin n → ℝ)
    (g : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp (∑ i, (-(u i : ℂ) ^ 2 / 2 + Complex.I * (u i : ℂ) * g i))

theorem cylinderExponential_character {n : ℕ}
    (g : EuclideanSpace ℂ (Fin n)) (u : Fin n → ℝ) (x : Fin n → ℝ) :
    character u x * cylinderExponential g x =
      characterAmplitude u g * cylinderExponential (g + imaginaryLabel u) x := by
  unfold character cylinderExponential characterAmplitude
  rw [← Finset.prod_mul_distrib]
  simp_rw [gaussianExponential_character]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  rfl

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianCylinderKernel
