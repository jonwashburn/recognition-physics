import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

namespace RecognitionPhysics.Derivation.Foundation.WilsonInverseMomentBounds

open MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def lowInverseMoment (μ : Measure Ω) (t θ : Ω → ℝ) (a : ℝ) (s : ℕ) : ℝ :=
  ∫ x, Set.indicator {x | t x < a} (fun y => θ y * (t y)⁻¹ ^ s) x ∂μ

theorem low_inverse_moment_cauchy_schwarz
    (μ : Measure Ω) (q0 q4 q8 : ℝ)
    (f g : Ω → ℝ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal 2) μ)
    (hg : MemLp g (ENNReal.ofReal 2) μ)
    (hprod : (∫ x, f x * g x ∂μ) = q4)
    (hf_sq : (∫ x, f x ^ 2 ∂μ) = q0)
    (hg_sq : (∫ x, g x ^ 2 ∂μ) = q8) :
    q4 ^ 2 ≤ q0 * q8 := by
  have hq0 : 0 ≤ q0 := by
    rw [← hf_sq]
    exact integral_nonneg (fun x => sq_nonneg (f x))
  have hq8 : 0 ≤ q8 := by
    rw [← hg_sq]
    exact integral_nonneg (fun x => sq_nonneg (g x))
  have hq4 : 0 ≤ q4 := by
    rw [← hprod]
    apply integral_nonneg_of_ae
    filter_upwards [hf0, hg0] with x hfx hgx
    exact mul_nonneg hfx hgx
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two hf0 hg0 hf hg
  have hf_sq_rpow : (∫ x, f x ^ (2 : ℝ) ∂μ) = q0 := by
    simpa only [Real.rpow_two] using hf_sq
  have hg_sq_rpow : (∫ x, g x ^ (2 : ℝ) ∂μ) = q8 := by
    simpa only [Real.rpow_two] using hg_sq
  rw [hprod, hf_sq_rpow, hg_sq_rpow] at hcs
  have hright : 0 ≤ q0 ^ (1 / 2 : ℝ) * q8 ^ (1 / 2 : ℝ) := by
    exact mul_nonneg (Real.rpow_nonneg hq0 _) (Real.rpow_nonneg hq8 _)
  have hsq := (sq_le_sq₀ hq4 hright).2 hcs
  have hs0 : (q0 ^ (1 / 2 : ℝ)) ^ 2 = q0 := by
    calc
      (q0 ^ (1 / 2 : ℝ)) ^ 2 =
          (q0 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = q0 ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hq0 _ _).symm
      _ = q0 := by norm_num
  have hs8 : (q8 ^ (1 / 2 : ℝ)) ^ 2 = q8 := by
    calc
      (q8 ^ (1 / 2 : ℝ)) ^ 2 =
          (q8 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = q8 ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hq8 _ _).symm
      _ = q8 := by norm_num
  simpa only [mul_pow, hs0, hs8] using hsq

theorem low_inverse_moment_cauchy_schwarz_of_factors
    (μ : Measure Ω) (t θ : Ω → ℝ) (a : ℝ)
    (f g : Ω → ℝ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hf : MemLp f (ENNReal.ofReal 2) μ)
    (hg : MemLp g (ENNReal.ofReal 2) μ)
    (hprod : (∫ x, f x * g x ∂μ) = lowInverseMoment μ t θ a 4)
    (hf_sq : (∫ x, f x ^ 2 ∂μ) = lowInverseMoment μ t θ a 0)
    (hg_sq : (∫ x, g x ^ 2 ∂μ) = lowInverseMoment μ t θ a 8) :
    (lowInverseMoment μ t θ a 4) ^ 2 ≤
      lowInverseMoment μ t θ a 0 * lowInverseMoment μ t θ a 8 := by
  exact low_inverse_moment_cauchy_schwarz μ
    (lowInverseMoment μ t θ a 0)
    (lowInverseMoment μ t θ a 4)
    (lowInverseMoment μ t θ a 8)
    f g hf0 hg0 hf hg hprod hf_sq hg_sq

theorem low_inverse_moment_cauchy_schwarz_sqrt
    (μ : Measure Ω) (t θ : Ω → ℝ) (a : ℝ)
    (hθ : ∀ x, 0 ≤ θ x)
    (hf : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x))
      (ENNReal.ofReal 2) μ)
    (hg : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x) *
        (t x)⁻¹ ^ 4) (ENNReal.ofReal 2) μ) :
    (lowInverseMoment μ t θ a 4) ^ 2 ≤
      lowInverseMoment μ t θ a 0 * lowInverseMoment μ t θ a 8 := by
  let w : Ω → ℝ := fun x => Set.indicator {x | t x < a} θ x
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_mem hxm]
      exact hθ x
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      rw [show w x = 0 by simp only [w, Set.indicator_of_notMem hxm]]
  have hf0 : 0 ≤ᵐ[μ] (fun x => Real.sqrt (w x)) :=
    Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg _)
  have hg0 : 0 ≤ᵐ[μ]
      (fun x => Real.sqrt (w x) * (t x)⁻¹ ^ 4) := by
    filter_upwards [] with x
    exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hprod :
      (∫ x, Real.sqrt (w x) *
        (Real.sqrt (w x) * (t x)⁻¹ ^ 4) ∂μ) =
        lowInverseMoment μ t θ a 4 := by
    refine integral_congr_ae ?_
    filter_upwards [] with x
    change Real.sqrt (w x) *
        (Real.sqrt (w x) * (t x)⁻¹ ^ 4) =
      Set.indicator {x | t x < a} (fun y => θ y * (t y)⁻¹ ^ 4) x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_mem hxm]
      rw [← mul_assoc, Real.mul_self_sqrt (hθ x)]
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_notMem hxm, Real.sqrt_zero,
        zero_mul, mul_zero]
  have hf_sq :
      (∫ x, (Real.sqrt (w x)) ^ 2 ∂μ) =
        lowInverseMoment μ t θ a 0 := by
    refine integral_congr_ae ?_
    filter_upwards [] with x
    change (Real.sqrt (w x)) ^ 2 =
      Set.indicator {x | t x < a} (fun y => θ y * (t y)⁻¹ ^ 0) x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_mem hxm, pow_zero, mul_one]
      rw [Real.sq_sqrt (hθ x)]
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_notMem hxm, Real.sqrt_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hg_sq :
      (∫ x, (Real.sqrt (w x) * (t x)⁻¹ ^ 4) ^ 2 ∂μ) =
        lowInverseMoment μ t θ a 8 := by
    refine integral_congr_ae ?_
    filter_upwards [] with x
    change (Real.sqrt (w x) * (t x)⁻¹ ^ 4) ^ 2 =
      Set.indicator {x | t x < a} (fun y => θ y * (t y)⁻¹ ^ 8) x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_mem hxm]
      rw [mul_pow, Real.sq_sqrt (hθ x), ← pow_mul]
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      simp only [w, Set.indicator_of_notMem hxm, Real.sqrt_zero,
        zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact low_inverse_moment_cauchy_schwarz_of_factors μ t θ a
    (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * (t x)⁻¹ ^ 4)
    hf0 hg0 hf hg hprod hf_sq hg_sq

theorem low_inverse_moment_cauchy_schwarz_sqrt_of_integrable_factors
    (μ : Measure Ω) (t θ : Ω → ℝ) (a : ℝ)
    (hθ : ∀ x, 0 ≤ θ x)
    (hf_meas : AEStronglyMeasurable
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x)) μ)
    (hg_meas : AEStronglyMeasurable
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x) *
        (t x)⁻¹ ^ 4) μ)
    (hf_sq : Integrable
      (fun x => (Real.sqrt (Set.indicator {x | t x < a} θ x)) ^ 2) μ)
    (hg_sq : Integrable
      (fun x => (Real.sqrt (Set.indicator {x | t x < a} θ x) *
        (t x)⁻¹ ^ 4) ^ 2) μ) :
    (lowInverseMoment μ t θ a 4) ^ 2 ≤
      lowInverseMoment μ t θ a 0 * lowInverseMoment μ t θ a 8 := by
  have hf : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x))
      (ENNReal.ofReal 2) μ := by
    have h := (memLp_two_iff_integrable_sq hf_meas).2 hf_sq
    simpa using h
  have hg : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x) *
        (t x)⁻¹ ^ 4) (ENNReal.ofReal 2) μ := by
    have h := (memLp_two_iff_integrable_sq hg_meas).2 hg_sq
    simpa using h
  exact low_inverse_moment_cauchy_schwarz_sqrt μ t θ a hθ hf hg

theorem low_inverse_moment_q4_bound
    (μ : Measure Ω) (t θ : Ω → ℝ) (a : ℝ)
    (hθ : ∀ x, 0 ≤ θ x)
    (hf : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x))
      (ENNReal.ofReal 2) μ)
    (hg : MemLp
      (fun x => Real.sqrt (Set.indicator {x | t x < a} θ x) *
        (t x)⁻¹ ^ 4) (ENNReal.ofReal 2) μ)
    (hq0_bound : lowInverseMoment μ t θ a 0 ≤ 4663 / 10 ^ 61)
    (hq8_bound : lowInverseMoment μ t θ a 8 ≤
      640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ)) :
    lowInverseMoment μ t θ a 4 < 7 / 10 ^ 18 := by
  have hq0 : 0 ≤ lowInverseMoment μ t θ a 0 := by
    unfold lowInverseMoment
    apply integral_nonneg_of_ae
    filter_upwards [] with x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      simpa only [Set.indicator_of_mem hxm, pow_zero, mul_one] using hθ x
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      rw [Set.indicator_of_notMem hxm]
      change (0 : ℝ) ≤ 0
      exact le_refl _
  have hq4 : 0 ≤ lowInverseMoment μ t θ a 4 := by
    unfold lowInverseMoment
    apply integral_nonneg_of_ae
    filter_upwards [] with x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      rw [Set.indicator_of_mem hxm]
      exact mul_nonneg (hθ x) (by positivity)
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      rw [Set.indicator_of_notMem hxm]
      change (0 : ℝ) ≤ 0
      exact le_refl _
  have hq8 : 0 ≤ lowInverseMoment μ t θ a 8 := by
    unfold lowInverseMoment
    apply integral_nonneg_of_ae
    filter_upwards [] with x
    by_cases hx : t x < a
    · have hxm : x ∈ {x : Ω | t x < a} := hx
      rw [Set.indicator_of_mem hxm]
      exact mul_nonneg (hθ x) (by positivity)
    · have hxm : x ∉ {x : Ω | t x < a} := hx
      rw [Set.indicator_of_notMem hxm]
      change (0 : ℝ) ≤ 0
      exact le_refl _
  have hcs := low_inverse_moment_cauchy_schwarz_sqrt μ t θ a hθ hf hg
  have hprod : lowInverseMoment μ t θ a 0 *
      lowInverseMoment μ t θ a 8 ≤
      (4663 / 10 ^ 61) *
        (640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ)) := by
    exact mul_le_mul hq0_bound hq8_bound hq8 (by positivity)
  have htarget :
      (4663 / 10 ^ 61 : ℝ) *
          (640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ)) <
        (7 / 10 ^ 18 : ℝ) ^ 2 := by
    norm_num [Nat.factorial]
  have hsq : (lowInverseMoment μ t θ a 4) ^ 2 <
      (7 / 10 ^ 18 : ℝ) ^ 2 :=
    lt_of_le_of_lt (hcs.trans hprod) htarget
  exact (sq_lt_sq₀ hq4 (by positivity)).mp hsq

theorem q4_lt_seven_mul_ten_neg_eighteen
    (q0 q4 q8 : ℝ)
    (hq0 : 0 ≤ q0) (hq4 : 0 ≤ q4) (hq8 : 0 ≤ q8)
    (hq0_bound : q0 ≤ 4663 / 10 ^ 61)
    (hq8_bound : q8 ≤
      640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ))
    (hcs : q4 ^ 2 ≤ q0 * q8) :
    q4 < 7 / 10 ^ 18 := by
  have hprod : q0 * q8 ≤
      (4663 / 10 ^ 61) *
        (640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ)) := by
    exact mul_le_mul hq0_bound hq8_bound hq8 (by positivity)
  have htarget :
      (4663 / 10 ^ 61 : ℝ) *
          (640000000 * (1 / 50 : ℝ) * (Nat.factorial 18 : ℕ)) <
        (7 / 10 ^ 18 : ℝ) ^ 2 := by
    norm_num [Nat.factorial]
  have hsq : q4 ^ 2 < (7 / 10 ^ 18 : ℝ) ^ 2 :=
    lt_of_le_of_lt (hcs.trans hprod) htarget
  exact (sq_lt_sq₀ hq4 (by positivity)).mp hsq

theorem source_inverse_constant_bounds
    (q4 U4 mminus2 : ℝ)
    (hq4 : 0 ≤ q4)
    (hq4_small : q4 < 7 / 10 ^ 18)
    (hU40 : 0 ≤ U4)
    (hm20 : 0 ≤ mminus2)
    (hU4 : U4 ≤ q4 + 9 * (50 : ℝ) ^ 4)
    (hm2 : mminus2 ≤ (1 / 50 : ℝ) ^ 2 * q4 + 2500) :
    U4 < 56250001 ∧ mminus2 < 2501 ∧
      9 * (1 / 2 : ℝ) ^ 4 * U4 * mminus2 < 80000000000 := by
  have hU4small : U4 < 56250001 := by
    norm_num at hU4
    nlinarith
  have hm2small : mminus2 < 2501 := by
    have hq4one : (1 / 50 : ℝ) ^ 2 * q4 < 1 := by
      nlinarith [hq4_small]
    nlinarith
  have hprod : U4 * mminus2 ≤ 56250001 * 2501 := by
    exact mul_le_mul hU4small.le hm2small.le hm20 (by norm_num)
  have hscaled :
      9 * (1 / 2 : ℝ) ^ 4 * U4 * mminus2 ≤
        9 * (1 / 2 : ℝ) ^ 4 * (56250001 * 2501) := by
    have hc : 0 ≤ 9 * (1 / 2 : ℝ) ^ 4 := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hc
  constructor
  · exact hU4small
  constructor
  · exact hm2small
  · norm_num at hscaled ⊢
    nlinarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonInverseMomentBounds
