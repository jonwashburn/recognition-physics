import RecognitionPhysics.Derivation.Foundation.WilsonYorTaylorRemainder
import RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound
import RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeArithmetic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeEnvelope

open MeasureTheory Real
open WilsonHartmanWatsonTaylorCancellation
open WilsonYorTaylorRemainder
open WilsonYorDensityBound
open WilsonYorSmallTimeArithmetic
open scoped BigOperators
noncomputable section

def coshTaylor (β : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, ((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j

theorem expNegTaylor_cosh (β : ℝ) (N : ℕ) (x : ℝ) :
    expNegTaylor (β * Real.cosh x) N = coshTaylor β N x := by
  unfold expNegTaylor coshTaylor
  apply Finset.sum_congr rfl
  intro j hj
  rw [show -(β * Real.cosh x) = (-β) * Real.cosh x by ring, mul_pow]
  ring_nf

private theorem integrable_gaussian_integer_exp_sine
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
        Real.sin (Real.pi * x / t)) := by
  have hshift : Integrable (fun x : ℝ =>
      Real.exp (-((x - (n : ℝ) * t) ^ 2) / (2 * t))) := by
    have h := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * t))).comp_sub_right
      ((n : ℝ) * t)
    apply h.congr
    filter_upwards [] with x
    congr 1
    field_simp [ne_of_gt ht]
  have hbase : Integrable (fun x : ℝ =>
      Real.exp ((n : ℝ) ^ 2 * t / 2) *
        Real.exp (-((x - (n : ℝ) * t) ^ 2) / (2 * t))) :=
    hshift.const_mul _
  have hprod := hbase.mul_bdd
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.sin (Real.pi * x / t)))
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using (abs_sin_le_one (Real.pi * x / t))))
  have heq (x : ℝ) :
      Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) =
        Real.exp ((n : ℝ) ^ 2 * t / 2) *
          Real.exp (-((x - (n : ℝ) * t) ^ 2) / (2 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ne_of_gt ht]
    ring
  apply hprod.congr
  filter_upwards [] with x
  rw [heq]

private theorem exp_integer_cosh_succ (n : ℤ) (j : ℕ) (x : ℝ) :
    Real.exp ((n : ℝ) * x) * Real.cosh x ^ (j + 1) =
      (1 / 2 : ℝ) *
        (Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j +
          Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j) := by
  have hp : Real.exp (((n + 1 : ℤ) : ℝ) * x) =
      Real.exp ((n : ℝ) * x) * Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hm : Real.exp (((n - 1 : ℤ) : ℝ) * x) =
      Real.exp ((n : ℝ) * x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [pow_succ, Real.cosh_eq, hp, hm]
  ring

private theorem integrable_gaussian_integer_exp_cosh_pow_sine
    {t : ℝ} (ht : 0 < t) (n : ℤ) (j : ℕ) :
    Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
        Real.cosh x ^ j * Real.sin (Real.pi * x / t)) := by
  induction j generalizing n with
  | zero => simpa using integrable_gaussian_integer_exp_sine ht n
  | succ j ih =>
      have hp := ih (n + 1)
      have hm := ih (n - 1)
      have hs := (hp.add hm).const_mul (1 / 2 : ℝ)
      apply hs.congr
      filter_upwards [] with x
      simp only [Pi.add_apply]
      have hrec := exp_integer_cosh_succ n j x
      calc
        (1 / 2 : ℝ) *
              ((Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) +
                Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) =
            Real.exp (-(x ^ 2) / (2 * t)) *
              ((1 / 2 : ℝ) *
                (Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j +
                  Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j)) *
                Real.sin (Real.pi * x / t) := by ring
        _ = Real.exp (-(x ^ 2) / (2 * t)) *
              (Real.exp ((n : ℝ) * x) * Real.cosh x ^ (j + 1)) *
                Real.sin (Real.pi * x / t) := by rw [hrec]
        _ = Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
              Real.cosh x ^ (j + 1) * Real.sin (Real.pi * x / t) := by ring

theorem integrable_gaussian_cosh_pow_sinh_sine
    {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ^ j * Real.sinh x *
        Real.sin (Real.pi * x / t)) := by
  have hp := integrable_gaussian_integer_exp_cosh_pow_sine ht (1 : ℤ) j
  have hm := integrable_gaussian_integer_exp_cosh_pow_sine ht (-1 : ℤ) j
  have hs := (hp.sub hm).const_mul (1 / 2 : ℝ)
  apply hs.congr
  filter_upwards [] with x
  dsimp
  rw [Real.sinh_eq]
  ring

theorem integral_coshTaylor_kernel_zero
    {β t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∫ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
        Real.sin (Real.pi * x / t)) = 0 := by
  have hterm (j : ℕ) : Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) *
        (((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j) *
          Real.sinh x * Real.sin (Real.pi * x / t)) := by
    exact (integrable_gaussian_cosh_pow_sinh_sine ht j).const_mul
      ((-β) ^ j / (Nat.factorial j : ℝ)) |>.congr (Filter.Eventually.of_forall (fun x => by ring))
  calc
    (∫ x : ℝ,
        Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
          Real.sin (Real.pi * x / t)) =
        ∫ x : ℝ, ∑ j ∈ Finset.range N,
          (Real.exp (-(x ^ 2) / (2 * t)) *
            (((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j) *
              Real.sinh x * Real.sin (Real.pi * x / t)) := by
      congr 1
      funext x
      unfold coshTaylor
      rw [mul_assoc, Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ Finset.range N, ∫ x : ℝ,
          (Real.exp (-(x ^ 2) / (2 * t)) *
            (((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j) *
              Real.sinh x * Real.sin (Real.pi * x / t)) := by
      rw [integral_finset_sum]
      intro j hj
      exact hterm j
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hz := gaussian_cosh_pow_sinh_sine_integral_zero ht j
      have heq :
          (∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * t)) *
              (((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j) *
                Real.sinh x * Real.sin (Real.pi * x / t)) =
            ((-β) ^ j / (Nat.factorial j : ℝ)) *
              ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ^ j *
                Real.sinh x * Real.sin (Real.pi * x / t) := by
        calc
          _ = ∫ x : ℝ, ((-β) ^ j / (Nat.factorial j : ℝ)) *
                (Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ^ j *
                  Real.sinh x * Real.sin (Real.pi * x / t)) := by
                congr 1
                funext x
                ring
          _ = _ := integral_const_mul _ _
      rw [heq, hz, mul_zero]

theorem yorKernel_taylor_remainder_le
    {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) {N : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    |yorKernel β t x -
        Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
          Real.sin (Real.pi * x / t)| ≤
      Real.exp (-(x ^ 2) / (2 * t)) * (β * Real.cosh x) ^ N /
        (Nat.factorial N : ℝ) * Real.sinh x := by
  have halg :
      yorKernel β t x -
          Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
            Real.sin (Real.pi * x / t) =
        Real.exp (-(x ^ 2) / (2 * t)) *
          (Real.exp (-(β * Real.cosh x)) - expNegTaylor (β * Real.cosh x) N) *
            Real.sinh x * Real.sin (Real.pi * x / t) := by
    rw [yorKernel, ← expNegTaylor_cosh β N x]
    ring
  rw [halg]
  have hrem := abs_exp_neg_sub_expNegTaylor
    (mul_nonneg hβ (Real.cosh_pos x).le) N
  have hsin : |Real.sin (Real.pi * x / t)| ≤ 1 := abs_sin_le_one _
  have hsinh : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  have hgauss : 0 ≤ Real.exp (-(x ^ 2) / (2 * t)) := (Real.exp_pos _).le
  calc
    |Real.exp (-(x ^ 2) / (2 * t)) *
          (Real.exp (-(β * Real.cosh x)) - expNegTaylor (β * Real.cosh x) N) *
          Real.sinh x * Real.sin (Real.pi * x / t)| ≤
        Real.exp (-(x ^ 2) / (2 * t)) *
          |Real.exp (-(β * Real.cosh x)) - expNegTaylor (β * Real.cosh x) N| *
          Real.sinh x * |Real.sin (Real.pi * x / t)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hgauss,
              abs_of_nonneg hsinh]
    _ ≤ Real.exp (-(x ^ 2) / (2 * t)) *
          ((β * Real.cosh x) ^ N / (Nat.factorial N : ℝ)) * Real.sinh x := by
            have hfirst := mul_le_mul_of_nonneg_left hrem hgauss
            have hsecond := mul_le_mul_of_nonneg_right hfirst hsinh
            have hcoef : 0 ≤ Real.exp (-(x ^ 2) / (2 * t)) *
                ((β * Real.cosh x) ^ N / (Nat.factorial N : ℝ)) * Real.sinh x := by
              positivity
            have hthird := mul_le_mul_of_nonneg_left hsin hcoef
            calc
              Real.exp (-(x ^ 2) / (2 * t)) *
                    |Real.exp (-(β * Real.cosh x)) -
                      expNegTaylor (β * Real.cosh x) N| * Real.sinh x *
                    |Real.sin (Real.pi * x / t)|
                  ≤ Real.exp (-(x ^ 2) / (2 * t)) *
                    ((β * Real.cosh x) ^ N / (Nat.factorial N : ℝ)) *
                    Real.sinh x * |Real.sin (Real.pi * x / t)| := by
                      exact mul_le_mul_of_nonneg_right hsecond (abs_nonneg _)
              _ ≤ Real.exp (-(x ^ 2) / (2 * t)) *
                    ((β * Real.cosh x) ^ N / (Nat.factorial N : ℝ)) *
                    Real.sinh x * 1 := hthird
              _ = _ := by ring_nf
    _ = Real.exp (-(x ^ 2) / (2 * t)) * (β * Real.cosh x) ^ N /
          (Nat.factorial N : ℝ) * Real.sinh x := by ring

theorem integral_Ioi_gaussian_linear_le
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-(x ^ 2) / (2 * t) + a * x)) ≤
      Real.exp (a ^ 2 * t) * Real.sqrt (Real.pi * t) := by
  have hpoint (x : ℝ) :
      Real.exp (-(x ^ 2) / (2 * t) + a * x) ≤
        Real.exp (a ^ 2 * t) * Real.exp (-(x ^ 2) / (4 * t)) := by
    have hid : -(x ^ 2) / (2 * t) + a * x =
        a ^ 2 * t - x ^ 2 / (4 * t) - (x - 2 * a * t) ^ 2 / (4 * t) := by
      field_simp [ne_of_gt ht]
      ring_nf
    rw [hid, ← Real.exp_add]
    gcongr
    have hq : 0 ≤ (x - 2 * a * t) ^ 2 / (4 * t) :=
      div_nonneg (sq_nonneg (x - 2 * a * t))
        (le_of_lt (by positivity : 0 < (4 * t : ℝ)))
    calc
      a ^ 2 * t - x ^ 2 / (4 * t) -
            (x - 2 * a * t) ^ 2 / (4 * t) ≤
          a ^ 2 * t - x ^ 2 / (4 * t) := sub_le_self _ hq
      _ = a ^ 2 * t + -x ^ 2 / (4 * t) := by ring
  have hgauss : IntegrableOn
      (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t))) (Set.Ioi 0) := by
    have hb : 0 < (1 / (4 * t) : ℝ) := by positivity
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (integrable_exp_neg_mul_sq hb).integrableOn
  have hdom : IntegrableOn
      (fun x : ℝ => Real.exp (a ^ 2 * t) *
        Real.exp (-(x ^ 2) / (4 * t))) (Set.Ioi 0) :=
    hgauss.const_mul _
  have hleft : IntegrableOn
      (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * t) + a * x)) (Set.Ioi 0) := by
    apply hdom.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint x
  calc
    (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(x ^ 2) / (2 * t) + a * x)) ≤
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (a ^ 2 * t) * Real.exp (-(x ^ 2) / (4 * t)) := by
      apply integral_mono_ae hleft hdom
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hpoint x
    _ = Real.exp (a ^ 2 * t) *
        (Real.sqrt (Real.pi / (1 / (4 * t))) / 2) := by
      rw [integral_const_mul]
      have hquad : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t))) =
          (fun x : ℝ => Real.exp (-(1 / (4 * t)) * x ^ 2)) := by
        funext x
        congr 1
        ring_nf
      rw [hquad, integral_gaussian_Ioi]
    _ = Real.exp (a ^ 2 * t) * Real.sqrt (Real.pi * t) := by
      have harg : Real.pi / (1 / (4 * t)) = 4 * (Real.pi * t) := by
        field_simp [ne_of_gt ht]
      rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hs4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (by norm_num)]
      rw [hs4]
      ring

theorem integrableOn_Ioi_gaussian_linear
    {a t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t) + a * x)) (Set.Ioi 0) := by
  have hpoint (x : ℝ) :
      Real.exp (-(x ^ 2) / (2 * t) + a * x) ≤
        Real.exp (a ^ 2 * t) * Real.exp (-(x ^ 2) / (4 * t)) := by
    have hid : -(x ^ 2) / (2 * t) + a * x =
        a ^ 2 * t - x ^ 2 / (4 * t) - (x - 2 * a * t) ^ 2 / (4 * t) := by
      field_simp [ne_of_gt ht]
      ring_nf
    rw [hid, ← Real.exp_add]
    gcongr
    have hq : 0 ≤ (x - 2 * a * t) ^ 2 / (4 * t) :=
      div_nonneg (sq_nonneg (x - 2 * a * t))
        (le_of_lt (by positivity : 0 < (4 * t : ℝ)))
    calc
      a ^ 2 * t - x ^ 2 / (4 * t) -
            (x - 2 * a * t) ^ 2 / (4 * t) ≤
          a ^ 2 * t - x ^ 2 / (4 * t) := sub_le_self _ hq
      _ = a ^ 2 * t + -x ^ 2 / (4 * t) := by ring
  have hgauss : IntegrableOn
      (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t))) (Set.Ioi 0) := by
    have hb : 0 < (1 / (4 * t) : ℝ) := by positivity
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (integrable_exp_neg_mul_sq hb).integrableOn
  have hdom : IntegrableOn
      (fun x : ℝ => Real.exp (a ^ 2 * t) *
        Real.exp (-(x ^ 2) / (4 * t))) (Set.Ioi 0) :=
    hgauss.const_mul _
  apply hdom.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_of_nonneg (Real.exp_pos _).le]
  exact hpoint x

private theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp x := by
  have hneg : Real.exp (-x) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.cosh_eq]
  nlinarith [Real.exp_pos x, Real.exp_pos (-x)]

private theorem sinh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ Real.exp x := by
  have hneg : Real.exp (-x) ≤ Real.exp x :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.sinh_eq]
  nlinarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem integral_abs_yorKernel_sub_coshTaylor_le
    {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) (N : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ),
      |yorKernel β t x -
        Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
          Real.sin (Real.pi * x / t)|) ≤
      (β ^ N / (Nat.factorial N : ℝ)) *
        (Real.exp (((N : ℝ) + 1) ^ 2 * t) * Real.sqrt (Real.pi * t)) := by
  let a : ℝ := (N : ℝ) + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hlin := integrableOn_Ioi_gaussian_linear (a := a) ht
  have henv : IntegrableOn (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) *
        (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x)) (Set.Ioi 0) := by
    have hmul := hlin.const_mul (β ^ N / (Nat.factorial N : ℝ))
    apply hmul.congr
    filter_upwards [] with x
    calc
      β ^ N / (Nat.factorial N : ℝ) *
            Real.exp (-(x ^ 2) / (2 * t) + a * x) =
          (β ^ N / (Nat.factorial N : ℝ)) *
            (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (a * x)) := by
              rw [← Real.exp_add]
      _ = Real.exp (-(x ^ 2) / (2 * t)) *
            (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x) := by ring
  have hleft : IntegrableOn (fun x : ℝ =>
      |yorKernel β t x -
        Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
          Real.sin (Real.pi * x / t)|) (Set.Ioi 0) := by
    have hm : Measurable (fun x : ℝ =>
        yorKernel β t x -
          Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
            Real.sin (Real.pi * x / t)) := by
      unfold yorKernel coshTaylor
      fun_prop
    have hmabs : Measurable (fun x : ℝ =>
        |yorKernel β t x -
          Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
            Real.sin (Real.pi * x / t)|) := by
      unfold yorKernel coshTaylor
      fun_prop
    apply henv.mono' hmabs.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_abs]
    have hrem := yorKernel_taylor_remainder_le hβ ht (N := N) (x := x) hx.le
    have hcosh := cosh_le_exp_of_nonneg hx.le
    have hsinh := sinh_le_exp_of_nonneg hx.le
    have hpow : (β * Real.cosh x) ^ N ≤ β ^ N * Real.exp ((N : ℝ) * x) := by
      calc
        (β * Real.cosh x) ^ N ≤ (β * Real.exp x) ^ N := by
          gcongr
        _ = β ^ N * Real.exp ((N : ℝ) * x) := by
          rw [mul_pow, ← Real.exp_nat_mul]
    have hprod : (β * Real.cosh x) ^ N * Real.sinh x ≤
        β ^ N * Real.exp (a * x) := by
      have hsinh0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx.le
      calc
        (β * Real.cosh x) ^ N * Real.sinh x ≤
            β ^ N * Real.exp ((N : ℝ) * x) * Real.exp x := by
              gcongr
        _ = β ^ N * Real.exp (a * x) := by
              dsimp [a]
              calc
                β ^ N * Real.exp ((N : ℝ) * x) * Real.exp x =
                    β ^ N * (Real.exp ((N : ℝ) * x) * Real.exp x) := by ring
                _ = β ^ N * Real.exp ((N : ℝ) * x + x) := by
                  rw [← Real.exp_add]
                _ = β ^ N * Real.exp (a * x) := by
                  congr 2
                  dsimp [a]
                  ring
    have hfac : 0 ≤ (Nat.factorial N : ℝ) := by positivity
    have hgauss : 0 ≤ Real.exp (-(x ^ 2) / (2 * t)) := (Real.exp_pos _).le
    have hscaled := mul_le_mul_of_nonneg_left hprod hgauss
    have hscaled' := (div_le_div_iff_of_pos_right
      (show 0 < (Nat.factorial N : ℝ) by positivity)).2 hscaled
    have hscaled'' :
        Real.exp (-(x ^ 2) / (2 * t)) * (β * Real.cosh x) ^ N /
              (Nat.factorial N : ℝ) * Real.sinh x ≤
            Real.exp (-(x ^ 2) / (2 * t)) *
              (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x) := by
      calc
        _ = (Real.exp (-(x ^ 2) / (2 * t)) *
              ((β * Real.cosh x) ^ N * Real.sinh x)) /
              (Nat.factorial N : ℝ) := by ring
        _ ≤ (Real.exp (-(x ^ 2) / (2 * t)) *
              (β ^ N * Real.exp (a * x))) /
              (Nat.factorial N : ℝ) := hscaled'
        _ = _ := by ring
    exact hrem.trans hscaled''
  calc
    (∫ x in Set.Ioi (0 : ℝ),
        |yorKernel β t x -
          Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
            Real.sin (Real.pi * x / t)|) ≤
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(x ^ 2) / (2 * t)) *
            (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x) := by
      apply integral_mono_ae hleft henv
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hrem := yorKernel_taylor_remainder_le hβ ht (N := N) (x := x) hx.le
      have hcosh := cosh_le_exp_of_nonneg hx.le
      have hsinh := sinh_le_exp_of_nonneg hx.le
      have hpow : (β * Real.cosh x) ^ N ≤ β ^ N * Real.exp ((N : ℝ) * x) := by
        calc
          (β * Real.cosh x) ^ N ≤ (β * Real.exp x) ^ N := by gcongr
          _ = β ^ N * Real.exp ((N : ℝ) * x) := by
            rw [mul_pow, ← Real.exp_nat_mul]
      have hprod : (β * Real.cosh x) ^ N * Real.sinh x ≤
          β ^ N * Real.exp (a * x) := by
        have hsinh0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx.le
        calc
          (β * Real.cosh x) ^ N * Real.sinh x ≤
              β ^ N * Real.exp ((N : ℝ) * x) * Real.exp x := by gcongr
          _ = β ^ N * Real.exp (a * x) := by
            dsimp [a]
            calc
              β ^ N * Real.exp ((N : ℝ) * x) * Real.exp x =
                  β ^ N * (Real.exp ((N : ℝ) * x) * Real.exp x) := by ring
              _ = β ^ N * Real.exp ((N : ℝ) * x + x) := by
                rw [← Real.exp_add]
              _ = β ^ N * Real.exp (a * x) := by
                congr 2
                dsimp [a]
                ring
      have hfac : 0 ≤ (Nat.factorial N : ℝ) := by positivity
      have hgauss : 0 ≤ Real.exp (-(x ^ 2) / (2 * t)) := (Real.exp_pos _).le
      have hscaled := mul_le_mul_of_nonneg_left hprod hgauss
      have hscaled' := (div_le_div_iff_of_pos_right
        (show 0 < (Nat.factorial N : ℝ) by positivity)).2 hscaled
      have hscaled'' :
          Real.exp (-(x ^ 2) / (2 * t)) * (β * Real.cosh x) ^ N /
                (Nat.factorial N : ℝ) * Real.sinh x ≤
              Real.exp (-(x ^ 2) / (2 * t)) *
                (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x) := by
        calc
          _ = (Real.exp (-(x ^ 2) / (2 * t)) *
                ((β * Real.cosh x) ^ N * Real.sinh x)) /
                (Nat.factorial N : ℝ) := by ring
          _ ≤ (Real.exp (-(x ^ 2) / (2 * t)) *
                (β ^ N * Real.exp (a * x))) /
                (Nat.factorial N : ℝ) := hscaled'
          _ = _ := by ring
      exact hrem.trans hscaled''
    _ = (β ^ N / (Nat.factorial N : ℝ)) *
        (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(x ^ 2) / (2 * t) + a * x)) := by
      have hrewrite : (fun x : ℝ =>
          Real.exp (-(x ^ 2) / (2 * t)) *
            (β ^ N / (Nat.factorial N : ℝ)) * Real.exp (a * x)) =
          (fun x : ℝ => (β ^ N / (Nat.factorial N : ℝ)) *
            (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (a * x))) := by
        funext x
        ring
      rw [hrewrite, integral_const_mul]
      apply congrArg (fun z : ℝ => (β ^ N / (Nat.factorial N : ℝ)) * z)
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Real.exp_add]
    _ ≤ (β ^ N / (Nat.factorial N : ℝ)) *
        (Real.exp (a ^ 2 * t) * Real.sqrt (Real.pi * t)) := by
      gcongr
      exact integral_Ioi_gaussian_linear_le ha ht
    _ = _ := by
      dsimp [a]

theorem coarse_ceiling_exponent_bound {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.pi ^ 2 / (2 * t) +
        ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t -
          ((Real.pi ^ 2 + 4) / 2) * (Nat.ceil (1 / t) : ℝ) ≤
      8 - 1 / t := by
  have hl : 1 / t ≤ (Nat.ceil (1 / t) : ℝ) := Nat.le_ceil _
  have hC : 0 ≤ (Real.pi ^ 2 + 4) / 2 := by positivity
  have hw := mul_le_mul_of_nonneg_left hl hC
  have hq := ceiling_gaussian_bound ht ht1
  have hq' : ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t ≤ 1 / t + 8 := by
    calc
      ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t =
          2 * (((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t / 2) := by ring
      _ ≤ 2 * (1 / (2 * t) + 4) := by gcongr
      _ = 1 / t + 8 := by ring
  have heq : Real.pi ^ 2 / (2 * t) + 1 / t -
      ((Real.pi ^ 2 + 4) / 2) * (1 / t) = -(1 / t) := by
    ring
  linarith

theorem coarse_optimized_factorial_gaussian_bound {β t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 < t) (ht1 : t ≤ 1) :
    β ^ Nat.ceil (1 / t) / ((Nat.ceil (1 / t)).factorial : ℝ) *
      exp (Real.pi ^ 2 / (2 * t) +
        ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t) ≤
      exp (β * exp ((Real.pi ^ 2 + 4) / 2) + 8) * exp (-(1 / t)) := by
  have hf := factorial_weight_bound β ((Real.pi ^ 2 + 4) / 2) hβ
    (Nat.ceil (1 / t))
  calc
    _ ≤ exp (β * exp ((Real.pi ^ 2 + 4) / 2) -
          ((Real.pi ^ 2 + 4) / 2) * (Nat.ceil (1 / t) : ℝ)) *
        exp (Real.pi ^ 2 / (2 * t) +
          ((Nat.ceil (1 / t) : ℝ) + 1) ^ 2 * t) := by gcongr
    _ ≤ exp (β * exp ((Real.pi ^ 2 + 4) / 2) + 8) *
        exp (-(1 / t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := coarse_ceiling_exponent_bound ht ht1
      linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeEnvelope
