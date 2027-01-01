import RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeEnvelope
import RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeMoments

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeThetaEnvelope

open MeasureTheory Real
open scoped BigOperators
open WilsonYorDensityBound WilsonYorSmallTimeEnvelope WilsonYorSmallTimeMoments
open WilsonHartmanWatsonTaylorCancellation
noncomputable section

private def yorTaylorTerm (β t : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (2 * t)) * coshTaylor β N x * Real.sinh x *
    Real.sin (Real.pi * x / t)

private theorem integrable_yorTaylorTerm {β t : ℝ} (ht : 0 < t) (N : ℕ) :
    Integrable (yorTaylorTerm β t N) := by
  have hsum : Integrable (fun x : ℝ =>
      ∑ j ∈ Finset.range N,
        (Real.exp (-(x ^ 2) / (2 * t)) *
          (((-β) ^ j / (Nat.factorial j : ℝ)) * Real.cosh x ^ j) *
            Real.sinh x * Real.sin (Real.pi * x / t))) := by
    apply integrable_finset_sum
    intro j hj
    exact (integrable_gaussian_cosh_pow_sinh_sine ht j).const_mul
      ((-β) ^ j / (Nat.factorial j : ℝ)) |>.congr
        (Filter.Eventually.of_forall (fun x => by ring))
  apply hsum.congr
  filter_upwards [] with x
  unfold yorTaylorTerm coshTaylor
  calc
    (∑ j ∈ Finset.range N,
        Real.exp (-(x ^ 2) / (2 * t)) *
          ((-β) ^ j / (Nat.factorial j : ℝ) * Real.cosh x ^ j) *
            Real.sinh x * Real.sin (Real.pi * x / t)) =
        (∑ j ∈ Finset.range N,
          Real.exp (-(x ^ 2) / (2 * t)) *
            ((-β) ^ j / (Nat.factorial j : ℝ) * Real.cosh x ^ j) *
              Real.sinh x) * Real.sin (Real.pi * x / t) := by
      rw [Finset.sum_mul]
    _ = (Real.exp (-(x ^ 2) / (2 * t)) *
        (∑ j ∈ Finset.range N,
          (-β) ^ j / (Nat.factorial j : ℝ) * Real.cosh x ^ j)) *
            Real.sinh x * Real.sin (Real.pi * x / t) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem yorTaylorTerm_neg {β t : ℝ} (N : ℕ) (x : ℝ) :
    yorTaylorTerm β t N (-x) = yorTaylorTerm β t N x := by
  have hc : coshTaylor β N (-x) = coshTaylor β N x := by
    unfold coshTaylor
    apply Finset.sum_congr rfl
    intro j hj
    rw [Real.cosh_neg]
  have hg : (-( (-x) ^ 2) / (2 * t)) = -(x ^ 2) / (2 * t) := by ring
  have hs : Real.sinh (-x) = -Real.sinh x := Real.sinh_neg x
  have hsin : Real.sin (Real.pi * (-x) / t) =
      -Real.sin (Real.pi * x / t) := by
    rw [show Real.pi * (-x) / t = -(Real.pi * x / t) by ring,
      Real.sin_neg]
  unfold yorTaylorTerm
  rw [hg, hc, hs, hsin]
  ring

private theorem integral_yorTaylorTerm_Ioi_zero
    {β t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), yorTaylorTerm β t N x) = 0 := by
  let f : ℝ → ℝ := yorTaylorTerm β t N
  have hf : Integrable f := integrable_yorTaylorTerm ht N
  have hneg : (∫ x in Set.Iic (0 : ℝ), f x) =
      ∫ x in Set.Ioi (0 : ℝ), f x := by
    calc
      (∫ x in Set.Iic (0 : ℝ), f x) =
          ∫ x in Set.Iic (0 : ℝ), f (-x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        exact (yorTaylorTerm_neg (β := β) (t := t) N x).symm
      _ = ∫ x in Set.Ioi (0 : ℝ), f x := by
        simpa using (integral_comp_neg_Iic (0 : ℝ) f)
  have hsplit : (∫ x in Set.Iic (0 : ℝ), f x) +
      (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x : ℝ, f x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
  have hzero := integral_coshTaylor_kernel_zero (β := β) ht N
  have hwhole : (∫ x : ℝ, f x) = 0 := by
    simpa [f, yorTaylorTerm] using hzero
  rw [hneg, hwhole] at hsplit
  have hz : (∫ x in Set.Ioi (0 : ℝ), f x) = 0 := by linarith
  simpa [f] using hz

theorem yorTheta_eq_taylor_remainder
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (N : ℕ) :
    yorTheta β t =
      β * Real.exp (Real.pi ^ 2 / (2 * t)) /
          Real.sqrt (2 * Real.pi ^ 3 * t) *
        ∫ x in Set.Ioi (0 : ℝ),
          (yorKernel β t x - yorTaylorTerm β t N x) := by
  have hK : IntegrableOn (yorKernel β t) (Set.Ioi (0 : ℝ)) :=
    integrableOn_yorKernel hβ ht
  have hT : IntegrableOn (yorTaylorTerm β t N) (Set.Ioi (0 : ℝ)) :=
    (integrable_yorTaylorTerm ht N).integrableOn
  have hsub : (∫ x in Set.Ioi (0 : ℝ),
      (yorKernel β t x - yorTaylorTerm β t N x)) =
      (∫ x in Set.Ioi (0 : ℝ), yorKernel β t x) := by
    rw [integral_sub hK hT, integral_yorTaylorTerm_Ioi_zero ht N, sub_zero]
  rw [yorTheta, hsub]

theorem abs_yorTheta_taylor_remainder_le
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (N : ℕ) :
    |yorTheta β t| ≤
      β * Real.exp (Real.pi ^ 2 / (2 * t)) /
          Real.sqrt (2 * Real.pi ^ 3 * t) *
        ((β ^ N / (Nat.factorial N : ℝ)) *
          (Real.exp (((N : ℝ) + 1) ^ 2 * t) *
            Real.sqrt (Real.pi * t))) := by
  rw [yorTheta_eq_taylor_remainder hβ ht N, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤
      β * Real.exp (Real.pi ^ 2 / (2 * t)) /
        Real.sqrt (2 * Real.pi ^ 3 * t))]
  apply mul_le_mul_of_nonneg_left
  · calc
      |∫ x in Set.Ioi (0 : ℝ), (yorKernel β t x - yorTaylorTerm β t N x)| ≤
          ∫ x in Set.Ioi (0 : ℝ),
            |yorKernel β t x - yorTaylorTerm β t N x| :=
        abs_integral_le_integral_abs
      _ ≤ _ := integral_abs_yorKernel_sub_coshTaylor_le (le_of_lt hβ) ht N
  positivity

private theorem prefactor_sqrt_mul_eq {t : ℝ} (ht : 0 < t) :
    Real.exp (Real.pi ^ 2 / (2 * t)) /
        Real.sqrt (2 * Real.pi ^ 3 * t) * Real.sqrt (Real.pi * t) =
      Real.exp (Real.pi ^ 2 / (2 * t)) / (Real.sqrt 2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hst : 0 < Real.pi * t := mul_pos hpi ht
  have h1 : 2 * Real.pi ^ 3 * t = (2 * Real.pi ^ 2) * (Real.pi * t) := by
    ring
  have hs2 : (Real.sqrt 2 * Real.pi) ^ 2 = 2 * Real.pi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt (2 * Real.pi ^ 2) = Real.sqrt 2 * Real.pi := by
    rw [← hs2, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hpi.le)]
  have hs : Real.sqrt (2 * Real.pi ^ 3 * t) =
      Real.sqrt 2 * Real.pi * Real.sqrt (Real.pi * t) := by
    rw [h1, Real.sqrt_mul (by positivity : 0 ≤ (2 * Real.pi ^ 2)), h2]
  rw [hs]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hst)]

theorem abs_yorTheta_smalltime_le
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (ht1 : t ≤ 1) :
    |yorTheta β t| ≤
      (β / (Real.sqrt 2 * Real.pi)) *
        (Real.exp (β * Real.exp ((Real.pi ^ 2 + 4) / 2) + 8) *
          Real.exp (-(1 / t))) := by
  let N : ℕ := Nat.ceil (1 / t)
  have hraw := abs_yorTheta_taylor_remainder_le hβ ht N
  have hscalar := coarse_optimized_factorial_gaussian_bound hβ.le ht ht1
  have hrewrite :
      β * Real.exp (Real.pi ^ 2 / (2 * t)) /
          Real.sqrt (2 * Real.pi ^ 3 * t) *
        ((β ^ N / (Nat.factorial N : ℝ)) *
          (Real.exp (((N : ℝ) + 1) ^ 2 * t) *
            Real.sqrt (Real.pi * t))) =
      (β / (Real.sqrt 2 * Real.pi)) *
        ((β ^ N / (Nat.factorial N : ℝ)) *
          Real.exp (Real.pi ^ 2 / (2 * t) + ((N : ℝ) + 1) ^ 2 * t)) := by
    calc
      _ = β * (β ^ N / (Nat.factorial N : ℝ)) *
          (Real.exp (Real.pi ^ 2 / (2 * t)) /
            Real.sqrt (2 * Real.pi ^ 3 * t) * Real.sqrt (Real.pi * t)) *
            Real.exp (((N : ℝ) + 1) ^ 2 * t) := by ring
      _ = β * (β ^ N / (Nat.factorial N : ℝ)) *
          (Real.exp (Real.pi ^ 2 / (2 * t)) /
            (Real.sqrt 2 * Real.pi)) *
            Real.exp (((N : ℝ) + 1) ^ 2 * t) := by
        rw [prefactor_sqrt_mul_eq ht]
      _ = (β / (Real.sqrt 2 * Real.pi)) *
          ((β ^ N / (Nat.factorial N : ℝ)) *
            (Real.exp (Real.pi ^ 2 / (2 * t)) *
              Real.exp (((N : ℝ) + 1) ^ 2 * t))) := by ring
      _ = _ := by
        rw [← Real.exp_add]
  rw [show Nat.ceil (1 / t) = N by rfl] at hscalar
  calc
    |yorTheta β t| ≤
        β * Real.exp (Real.pi ^ 2 / (2 * t)) /
            Real.sqrt (2 * Real.pi ^ 3 * t) *
          ((β ^ N / (Nat.factorial N : ℝ)) *
            (Real.exp (((N : ℝ) + 1) ^ 2 * t) *
              Real.sqrt (Real.pi * t))) := hraw
    _ = (β / (Real.sqrt 2 * Real.pi)) *
          ((β ^ N / (Nat.factorial N : ℝ)) *
            Real.exp (Real.pi ^ 2 / (2 * t) + ((N : ℝ) + 1) ^ 2 * t)) := hrewrite
    _ ≤ (β / (Real.sqrt 2 * Real.pi)) *
          (Real.exp (β * Real.exp ((Real.pi ^ 2 + 4) / 2) + 8) *
            Real.exp (-(1 / t))) := by
      gcongr

theorem integrableOn_yorTheta_inverse_moment
    {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-s) * yorTheta β t)
      (Set.Ioc (0 : ℝ) 1) := by
  let C : ℝ := β / (Real.sqrt 2 * Real.pi) *
    Real.exp (β * Real.exp ((Real.pi ^ 2 + 4) / 2) + 8)
  apply integrableOn_inverse_moment_of_envelope (C := C)
    (measurable_yorTheta β)
  intro t ht ht1
  calc
    |yorTheta β t| ≤
        (β / (Real.sqrt 2 * Real.pi)) *
          (Real.exp (β * Real.exp ((Real.pi ^ 2 + 4) / 2) + 8) *
            Real.exp (-(1 / t))) :=
      abs_yorTheta_smalltime_le hβ ht ht1
    _ = C * Real.exp (-(1 / t)) := by
      dsimp [C]
      ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorSmallTimeThetaEnvelope
