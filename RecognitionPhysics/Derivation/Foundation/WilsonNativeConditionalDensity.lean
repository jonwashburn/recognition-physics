import RecognitionPhysics.Derivation.Foundation.WilsonGaussianCompletion
import RecognitionPhysics.Derivation.Foundation.WilsonCompletionReferenceLaw

namespace RecognitionPhysics.Derivation.Foundation.WilsonNativeConditionalDensity

open Complex Real MeasureTheory
open scoped BigOperators ENNReal Topology
open WilsonFiniteCharacterExpansion WilsonFourierCompletion
open WilsonGaussianCompletion WilsonCompletionReferenceLaw
open WilsonTiltedReferenceLaw
noncomputable section

def exteriorCoeff
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ) (n : ℤ) : ℝ :=
  (completion A (fun p k => gaussianCoeffComplex (tout p) k)
      (fun e => -(n * column e))).re /
    (completion A (fun p k => gaussianCoeffComplex (tout p) k) 0).re

private lemma exterior_completion_den_pos
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p) :
    0 < (completion A (fun p k => gaussianCoeffComplex (tout p) k) 0).re := by
  exact lt_of_lt_of_le zero_lt_one
    (gaussian_completion_zero_re_ge_one A tout htout)

private lemma exterior_completion_num_nonneg
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (n : ℤ) :
    0 ≤ (completion A (fun p k => gaussianCoeffComplex (tout p) k)
      (fun e => -(n * column e))).re := by
  exact (gaussian_completion_nonnegative A tout htout
    (fun e => -(n * column e))).1

theorem exteriorCoeff_bounds
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (n : ℤ) :
    0 ≤ exteriorCoeff A tout column n ∧ exteriorCoeff A tout column n ≤ 1 := by
  have hden := exterior_completion_den_pos A tout htout
  have hnum := exterior_completion_num_nonneg A tout htout column n
  have hnorm := gaussian_completion_norm_le_zero A tout htout
    (fun e => -(n * column e))
  have hnum_le :
      (completion A (fun p k => gaussianCoeffComplex (tout p) k)
        (fun e => -(n * column e))).re ≤
        (completion A (fun p k => gaussianCoeffComplex (tout p) k) 0).re :=
    (re_le_norm _).trans hnorm
  constructor
  · exact div_nonneg hnum hden.le
  · unfold exteriorCoeff
    apply (div_le_iff₀ hden).2
    simpa only [one_mul] using hnum_le

theorem exteriorCoeff_zero
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) :
    exteriorCoeff A tout column 0 = 1 := by
  have hden := exterior_completion_den_pos A tout htout
  have hzero : (fun e : E => -(0 * column e)) = 0 := by
    funext e
    simp
  unfold exteriorCoeff
  rw [hzero]
  exact div_self (ne_of_gt hden)

def gaussianCompletionWeight
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → ℝ) (x : Ω) : ℝ :=
  completionWeight (exteriorCoeff A tout column)
    (fun n y => gaussianCoeff (t y) n) x

def gaussianThetaWeight
    {Ω : Type*} [MeasurableSpace Ω] (t : Ω → ℝ) (x : Ω) : ℝ :=
  thetaWeight (fun n y => gaussianCoeff (t y) n) x

private lemma gaussian_kernel_summable
    {Ω : Type*} [MeasurableSpace Ω] (t : Ω → ℝ) (ht : ∀ x, 0 < t x)
    (x : Ω) : Summable (fun n : ℤ => gaussianCoeff (t x) n) := by
  have h := summable_gaussianCoeff (ht x)
  apply h.congr
  intro n
  exact abs_of_nonneg (gaussianCoeff_nonneg n)

private lemma gaussian_kernel_measurable
    {Ω : Type*} [MeasurableSpace Ω] (t : Ω → ℝ) (htm : Measurable t)
    (n : ℤ) : Measurable (fun x => gaussianCoeff (t x) n) := by
  have harg0 := (htm.mul_const ((n : ℝ) ^ 2)).neg.div_const 2
  have harg : Measurable (fun x => -t x * (n : ℝ) ^ 2 / 2) := by
    convert harg0 using 1
    funext x
    ring
  exact Real.continuous_exp.measurable.comp harg

theorem gaussian_completion_weight_bounds
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (x : Ω) :
    1 ≤ gaussianCompletionWeight A tout column t x ∧
      gaussianCompletionWeight A tout column t x ≤ gaussianThetaWeight t x := by
  apply completion_weight_bounds (exteriorCoeff A tout column)
    (fun n y => gaussianCoeff (t y) n)
    (fun n => exteriorCoeff_bounds A tout htout column n)
    (exteriorCoeff_zero A tout htout column)
    (fun n y => gaussianCoeff_nonneg n)
    (fun y => by simp [gaussianCoeff])
    (fun y => gaussian_kernel_summable t ht y) x

theorem gaussian_completion_weight_measurable
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htm : Measurable t) :
    Measurable (gaussianCompletionWeight A tout column t) := by
  unfold gaussianCompletionWeight
  apply measurable_completion_weight
    (exteriorCoeff A tout column) (fun n y => gaussianCoeff (t y) n)
    (fun n => exteriorCoeff_bounds A tout htout column n)
    (fun n y => gaussianCoeff_nonneg n)
    (fun y => gaussian_kernel_summable t ht y)
    (fun n => gaussian_kernel_measurable t htm n)

theorem gaussian_completion_normalizer_series
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (μ : Measure Ω) (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htm : Measurable t)
    (hθ : Integrable (gaussianThetaWeight t) μ) :
    HasSum
      (fun n => exteriorCoeff A tout column n *
        ∫ x, gaussianCoeff (t x) n ∂μ)
      (∫ x, gaussianCompletionWeight A tout column t x ∂μ) := by
  apply completion_normalizer_series μ (exteriorCoeff A tout column)
    (fun n y => gaussianCoeff (t y) n)
    (fun n => exteriorCoeff_bounds A tout htout column n)
    (fun n y => gaussianCoeff_nonneg n)
    (fun y => gaussian_kernel_summable t ht y)
    (fun n => gaussian_kernel_measurable t htm n) hθ

theorem gaussian_reference_law
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : P → E → ℤ) (tout : P → ℝ) (htout : ∀ p, 0 < tout p)
    (column : E → ℤ) (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htm : Measurable t)
    (hθ : Integrable (gaussianThetaWeight t) μ)
    (hθ9 : (∫ x, gaussianThetaWeight t x ∂μ) ≤ 9) :
    IsProbabilityMeasure
        (referenceTilt μ (gaussianCompletionWeight A tout column t)) ∧
      (∀ x, (1 : ℝ) / 9 ≤
        gaussianCompletionWeight A tout column t x /
          (∫ y, gaussianCompletionWeight A tout column t y ∂μ) ∧
        gaussianCompletionWeight A tout column t x /
          (∫ y, gaussianCompletionWeight A tout column t y ∂μ) ≤
            gaussianThetaWeight t x) := by
  apply completion_reference_law μ (exteriorCoeff A tout column)
    (fun n y => gaussianCoeff (t y) n)
    (fun n => exteriorCoeff_bounds A tout htout column n)
    (exteriorCoeff_zero A tout htout column)
    (fun n y => gaussianCoeff_nonneg n)
    (fun y => by simp [gaussianCoeff])
    (fun y => gaussian_kernel_summable t ht y)
    (fun n => gaussian_kernel_measurable t htm n) hθ hθ9

end
end RecognitionPhysics.Derivation.Foundation.WilsonNativeConditionalDensity
