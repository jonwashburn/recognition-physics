import RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonStieltjes

namespace RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonTaylorCancellation

open MeasureTheory Real
open WilsonHartmanWatsonStieltjes
open scoped BigOperators
noncomputable section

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

theorem gaussian_integer_exp_sum_sine_integral_zero
    {t : ℝ} (ht : 0 < t) (s : Finset ℤ) (c : ℤ → ℝ) :
    (∫ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * t)) *
        (Finset.sum s (fun n => c n * Real.exp ((n : ℝ) * x))) *
          Real.sin (Real.pi * x / t)) = 0 := by
  have hterm (n : ℤ) : Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * t)) *
        (c n * Real.exp ((n : ℝ) * x)) *
          Real.sin (Real.pi * x / t)) := by
    have h := integrable_gaussian_integer_exp_sine ht n
    apply (h.const_mul (c n)).congr
    filter_upwards [] with x
    ring
  calc
    (∫ x : ℝ,
          Real.exp (-(x ^ 2) / (2 * t)) *
          (Finset.sum s (fun n => c n * Real.exp ((n : ℝ) * x))) *
            Real.sin (Real.pi * x / t)) =
        ∫ x : ℝ, Finset.sum s (fun n => (Real.exp (-(x ^ 2) / (2 * t)) *
          (c n * Real.exp ((n : ℝ) * x)) *
            Real.sin (Real.pi * x / t))) := by
      congr 1
      funext x
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Finset.sum s (fun n => ∫ x : ℝ, (Real.exp (-(x ^ 2) / (2 * t)) *
          (c n * Real.exp ((n : ℝ) * x)) *
            Real.sin (Real.pi * x / t))) :=
      integral_finset_sum s (fun n hn => hterm n)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have h := gaussian_sine_integer_integral ht n
      calc
        (∫ x : ℝ, (Real.exp (-(x ^ 2) / (2 * t)) *
            (c n * Real.exp ((n : ℝ) * x)) *
              Real.sin (Real.pi * x / t))) =
            ∫ x : ℝ, c n * (Real.exp (-(x ^ 2) / (2 * t)) *
              Real.exp ((n : ℝ) * x) * Real.sin (Real.pi * x / t)) := by
                congr 1
                funext x
                ring
        _ = c n * ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
              Real.exp ((n : ℝ) * x) * Real.sin (Real.pi * x / t) :=
          integral_const_mul (μ := volume) (c n)
            (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * t)) *
              Real.exp ((n : ℝ) * x) * Real.sin (Real.pi * x / t))
        _ = 0 := by rw [h, mul_zero]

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
  | zero =>
      simpa using integrable_gaussian_integer_exp_sine ht n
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

theorem gaussian_integer_exp_cosh_pow_sine_integral_zero
    {t : ℝ} (ht : 0 < t) (n : ℤ) (j : ℕ) :
    (∫ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
        Real.cosh x ^ j * Real.sin (Real.pi * x / t)) = 0 := by
  induction j generalizing n with
  | zero =>
      simpa using gaussian_sine_integer_integral ht n
  | succ j ih =>
      have hp := ih (n + 1)
      have hm := ih (n - 1)
      have hpI := integrable_gaussian_integer_exp_cosh_pow_sine ht (n + 1) j
      have hmI := integrable_gaussian_integer_exp_cosh_pow_sine ht (n - 1) j
      calc
        (∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
              Real.cosh x ^ (j + 1) * Real.sin (Real.pi * x / t)) =
            ∫ x : ℝ, (1 / 2 : ℝ) *
              (Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t) +
                Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) := by
              apply integral_congr_ae
              filter_upwards [] with x
              have hrec := exp_integer_cosh_succ n j x
              calc
                Real.exp (-(x ^ 2) / (2 * t)) * Real.exp ((n : ℝ) * x) *
                      Real.cosh x ^ (j + 1) * Real.sin (Real.pi * x / t) =
                    Real.exp (-(x ^ 2) / (2 * t)) *
                      (Real.exp ((n : ℝ) * x) * Real.cosh x ^ (j + 1)) *
                        Real.sin (Real.pi * x / t) := by ring
                _ = Real.exp (-(x ^ 2) / (2 * t)) *
                      ((1 / 2 : ℝ) *
                        (Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j +
                          Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j)) *
                        Real.sin (Real.pi * x / t) := by rw [hrec]
                _ = (1 / 2 : ℝ) *
                    (Real.exp (-(x ^ 2) / (2 * t)) *
                        Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                          Real.sin (Real.pi * x / t) +
                      Real.exp (-(x ^ 2) / (2 * t)) *
                        Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                          Real.sin (Real.pi * x / t)) := by ring
        _ = (1 / 2 : ℝ) * ∫ x : ℝ,
              (Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t) +
                Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) :=
            integral_const_mul (μ := volume) (1 / 2 : ℝ)
              (fun x : ℝ =>
                Real.exp (-(x ^ 2) / (2 * t)) *
                    Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                      Real.sin (Real.pi * x / t) +
                  Real.exp (-(x ^ 2) / (2 * t)) *
                    Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                      Real.sin (Real.pi * x / t))
        _ = (1 / 2 : ℝ) *
              ((∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) +
                ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) *
                  Real.exp (((n - 1 : ℤ) : ℝ) * x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)) := by
            rw [integral_add hpI hmI]
        _ = 0 := by rw [hp, hm, add_zero, mul_zero]

theorem gaussian_cosh_pow_sinh_sine_integral_zero
    {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (∫ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ^ j * Real.sinh x *
        Real.sin (Real.pi * x / t)) = 0 := by
  have hp := integrable_gaussian_integer_exp_cosh_pow_sine ht (1 : ℤ) j
  have hm := integrable_gaussian_integer_exp_cosh_pow_sine ht (-1 : ℤ) j
  have hsub := hp.sub hm
  calc
    (∫ x : ℝ,
        Real.exp (-(x ^ 2) / (2 * t)) * Real.cosh x ^ j * Real.sinh x *
          Real.sin (Real.pi * x / t)) =
        ∫ x : ℝ, (1 / 2 : ℝ) *
          (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x * Real.cosh x ^ j *
              Real.sin (Real.pi * x / t) -
            Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) * Real.cosh x ^ j *
              Real.sin (Real.pi * x / t)) := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [Real.sinh_eq]
            ring
    _ = (1 / 2 : ℝ) * ∫ x : ℝ,
          (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x * Real.cosh x ^ j *
              Real.sin (Real.pi * x / t) -
            Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) * Real.cosh x ^ j *
              Real.sin (Real.pi * x / t)) :=
        by
          simpa only using
            (integral_const_mul (μ := volume) (1 / 2 : ℝ)
              (fun x : ℝ =>
                Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t) -
                  Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) * Real.cosh x ^ j *
                    Real.sin (Real.pi * x / t)))
        _ = (1 / 2 : ℝ) *
          ((∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x *
              Real.cosh x ^ j * Real.sin (Real.pi * x / t)) -
            ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) *
              Real.cosh x ^ j * Real.sin (Real.pi * x / t)) := by
        have hsubI := integral_sub hp hm
        have hsubI' :
            (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x *
                Real.cosh x ^ j * Real.sin (Real.pi * x / t) -
              Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) *
                Real.cosh x ^ j * Real.sin (Real.pi * x / t)) =
              (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x *
                Real.cosh x ^ j * Real.sin (Real.pi * x / t)) -
                ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) *
                  Real.cosh x ^ j * Real.sin (Real.pi * x / t) := by
          convert hsubI using 1 <;> norm_num
        rw [hsubI']
    _ = 0 := by
      have hp0 : (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp x *
          Real.cosh x ^ j * Real.sin (Real.pi * x / t)) = 0 := by
        convert gaussian_integer_exp_cosh_pow_sine_integral_zero ht (1 : ℤ) j using 1 <;>
          norm_num
      have hm0 : (∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-x) *
          Real.cosh x ^ j * Real.sin (Real.pi * x / t)) = 0 := by
        convert gaussian_integer_exp_cosh_pow_sine_integral_zero ht (-1 : ℤ) j using 1 <;>
          norm_num
      rw [hp0, hm0, sub_zero, mul_zero]

end
end RecognitionPhysics.Derivation.Foundation.WilsonHartmanWatsonTaylorCancellation
