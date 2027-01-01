import RecognitionPhysics.Derivation.Foundation.WilsonSingleFaceDisintegration

namespace RecognitionPhysics.Derivation.Foundation.WilsonFiniteProductReferenceDisintegration

open MeasureTheory
open scoped BigOperators ENNReal Topology
open WilsonFiniteCharacterExpansion WilsonFourierCompletion
open WilsonGaussianCompletion WilsonNativeConditionalDensity
open WilsonCompletionReferenceLaw
open WilsonSingleFaceDisintegration
noncomputable section

def oneFaceChargeKernel
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (x : Ω) (n : ℤ) : ℝ :=
  exteriorCoeff A tout column n * gaussianCoeff (t x) n /
    gaussianCompletionWeight A tout column t x

private lemma oneFaceWeight_pos
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) :
    0 < gaussianCompletionWeight A tout column t x := by
  exact lt_of_lt_of_le zero_lt_one
    (gaussian_completion_weight_bounds A tout htout column t ht x).1

theorem oneFaceChargeKernel_nonneg
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) (n : ℤ) :
    0 ≤ oneFaceChargeKernel A tout column t x n := by
  unfold oneFaceChargeKernel
  exact div_nonneg
    (mul_nonneg
      (exteriorCoeff_bounds A tout htout column n).1
      (gaussianCoeff_nonneg n))
    (oneFaceWeight_pos A tout column t ht htout x).le

theorem oneFaceChargeKernel_sum
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) :
    ∑' n : ℤ, oneFaceChargeKernel A tout column t x n = 1 := by
  have hweight := oneFaceWeight_pos A tout column t ht htout x
  unfold oneFaceChargeKernel
  rw [tsum_div_const]
  exact div_self (ne_of_gt hweight)

theorem oneFaceChargeKernel_mul_weight
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) (n : ℤ) :
    gaussianCompletionWeight A tout column t x *
        oneFaceChargeKernel A tout column t x n =
      exteriorCoeff A tout column n * gaussianCoeff (t x) n := by
  unfold oneFaceChargeKernel
  field_simp [ne_of_gt (oneFaceWeight_pos A tout column t ht htout x)]

theorem oneFaceChargeKernel_eq_full_sector_ratio
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) (n : ℤ) :
    oneFaceChargeKernel A tout column t x n =
      (gaussianCoeffComplex (t x) n *
        completion A (fun p k => gaussianCoeffComplex (tout p) k)
          (fun e => -(n * column e))).re /
        (completion (adjoinColumn A column)
          (adjoinCoefficients
            (fun p k => gaussianCoeffComplex (tout p) k)
            (fun m => gaussianCoeffComplex (t x) m)) 0).re := by
  let C0 : ℂ := completion A
    (fun p k => gaussianCoeffComplex (tout p) k) 0
  let Cn : ℤ → ℂ := fun m => completion A
    (fun p k => gaussianCoeffComplex (tout p) k)
      (fun e => -(m * column e))
  let Cfull : ℂ := completion (adjoinColumn A column)
    (adjoinCoefficients
      (fun p k => gaussianCoeffComplex (tout p) k)
      (fun m => gaussianCoeffComplex (t x) m)) 0
  have hC0 : 0 < C0.re := by
    dsimp [C0]
    exact lt_of_lt_of_le zero_lt_one
      (gaussian_completion_zero_re_ge_one A tout htout)
  have hCn_real (m : ℤ) : Cn m = (Cn m).re := by
    apply Complex.ext
    · rfl
    · simpa [Cn] using (gaussian_completion_nonnegative A tout htout
        (fun e => -(m * column e))).2
  have hfull : 0 < Cfull.re := by
    let tall : Option P → ℝ := fun q =>
      match q with
      | none => t x
      | some p => tout p
    have htall : ∀ q, 0 < tall q := by
      intro q
      cases q with
      | none => exact ht x
      | some p => exact htout p
    have h := gaussian_completion_zero_re_ge_one
      (adjoinColumn A column) tall htall
    have hcoef :
        (fun q k => gaussianCoeffComplex (tall q) k) =
          adjoinCoefficients
            (fun p k => gaussianCoeffComplex (tout p) k)
            (fun m => gaussianCoeffComplex (t x) m) := by
      funext q k
      cases q <;> rfl
    dsimp [Cfull, tall]
    rw [← hcoef]
    exact lt_of_lt_of_le zero_lt_one h
  have hratio := gaussianCompletionWeight_eq_adjoined_div
    A tout column t ht htout x
  have hnum (m : ℤ) :
      (gaussianCoeffComplex (t x) m * Cn m).re =
        gaussianCoeff (t x) m * (Cn m).re := by
    rw [hCn_real m]
    simp only [gaussianCoeffComplex, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, mul_zero, sub_zero]
  unfold oneFaceChargeKernel exteriorCoeff
  rw [hratio]
  change ((Cn n).re / C0.re * gaussianCoeff (t x) n) /
      (Cfull.re / C0.re) =
    (gaussianCoeffComplex (t x) n * Cn n).re / Cfull.re
  rw [hnum n]
  field_simp [hC0.ne', hfull.ne']

end
end RecognitionPhysics.Derivation.Foundation.WilsonFiniteProductReferenceDisintegration
