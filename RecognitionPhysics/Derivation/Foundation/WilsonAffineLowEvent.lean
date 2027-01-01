import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
import RecognitionPhysics.Derivation.Foundation.WilsonAffineMomentGram
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace RecognitionPhysics.Derivation.Foundation.WilsonAffineLowEvent

open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open RecognitionPhysics.Derivation.Foundation.WilsonAffineMomentGram
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem affine_low_event_suppression
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t d rho theta : Ω → ℝ) (alpha beta b a C B : ℝ)
    (hb : 0 < b) (ht : ∀ x, 0 < t x) (hd : ∀ x, 0 < d x)
    (hl : ∀ x, t x / b ≤ d x) (hu : ∀ x, d x ≤ 1)
    (hrlo : ∀ x, (1 : ℝ) / 9 ≤ rho x)
    (hrhi : ∀ x, rho x ≤ theta x)
    (hB : B = ∫ x, (alpha + beta * t x) ^ 2 ∂μ)
    (hC : 0 ≤ C)
    (hEval : ∀ x, (alpha + beta * t x) ^ 2 ≤ C * B)
    (hP2 : Integrable (fun x => (alpha + beta * t x) ^ 2) μ)
    (hP4 : Integrable (fun x => (alpha + beta * t x) ^ 4) μ)
    (hiLow : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4) μ)
    (hiFull : Integrable (fun x => rho x *
      ((alpha + beta * t x) / d x) ^ 4) μ)
    (hq4 : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * theta x *
        (t x)⁻¹ ^ 4) μ) :
    (∫ x, Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4 ∂μ) ≤
      (b ^ 4 * C ^ 2 * B ^ 2) *
        (∫ x, Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * theta x *
          (t x)⁻¹ ^ 4 ∂μ) ∧
      B ^ 2 / 9 ≤ ∫ x, rho x * ((alpha + beta * t x) / d x) ^ 4 ∂μ := by
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact integral_nonneg (fun x => by positivity)
  have hCB0 : 0 ≤ C * B := mul_nonneg hC hB0
  have hK0 : 0 ≤ b ^ 4 * C ^ 2 * B ^ 2 := by positivity
  have hlow_point : ∀ x,
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
          ((alpha + beta * t x) / d x) ^ 4 ≤
        (b ^ 4 * C ^ 2 * B ^ 2) *
          (Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * theta x *
            (t x)⁻¹ ^ 4) := by
    intro x
    by_cases hxa : t x < a
    · have hmem : x ∈ {x | t x < a} := hxa
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
      have hrho0 : 0 ≤ rho x := by linarith [hrlo x]
      have htheta0 : 0 ≤ theta x := (hrho0.trans (hrhi x))
      have hresp := fourth_response_bounds b (t x) (d x)
        (alpha + beta * t x) (hb) (ht x) (hd x) (hl x) (hu x)
      have hP4 : (alpha + beta * t x) ^ 4 ≤ (C * B) ^ 2 := by
        nlinarith [hEval x, sq_nonneg ((alpha + beta * t x) ^ 2)]
      have hscaled : b ^ 4 * (alpha + beta * t x) ^ 4 *
          (t x)⁻¹ ^ 4 ≤ b ^ 4 * (C * B) ^ 2 * (t x)⁻¹ ^ 4 := by
        have hcoef : 0 ≤ b ^ 4 * (t x)⁻¹ ^ 4 := by positivity
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hP4 hcoef
      calc
        rho x * ((alpha + beta * t x) / d x) ^ 4 ≤
            theta x * ((alpha + beta * t x) / d x) ^ 4 :=
          mul_le_mul_of_nonneg_right (hrhi x) (by positivity)
        _ ≤ theta x * (b ^ 4 * (alpha + beta * t x) ^ 4 *
            (t x)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left hresp.2 htheta0
        _ ≤ theta x * (b ^ 4 * (C * B) ^ 2 * (t x)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left hscaled htheta0
        _ = (b ^ 4 * C ^ 2 * B ^ 2) *
            (theta x * (t x)⁻¹ ^ 4) := by ring
    · have hmem : x ∉ {x | t x < a} := hxa
      simp only [Set.indicator_of_notMem hmem, Pi.one_apply, zero_mul, mul_zero,
        le_refl]
  have hupper := integral_mono hiLow
    (hq4.const_mul (b ^ 4 * C ^ 2 * B ^ 2)) hlow_point
  rw [integral_const_mul] at hupper

  have hjensen_point : ∀ x,
      2 * B * (alpha + beta * t x) ^ 2 ≤
        (alpha + beta * t x) ^ 4 + B ^ 2 := by
    intro x
    nlinarith [sq_nonneg ((alpha + beta * t x) ^ 2 - B)]
  have hjensen := integral_mono (hP2.const_mul (2 * B))
    (hP4.add (integrable_const (B ^ 2))) hjensen_point
  simp only [Pi.add_apply] at hjensen
  rw [integral_const_mul,
    integral_add
      (f := fun x => (alpha + beta * t x) ^ 4)
      (g := fun _ : Ω => B ^ 2) hP4 (integrable_const _),
    integral_const] at hjensen
  simp only [probReal_univ, one_smul] at hjensen
  have hfourth : B ^ 2 ≤ ∫ x, (alpha + beta * t x) ^ 4 ∂μ := by
    nlinarith [hjensen]

  have hfull_point : ∀ x,
      ((1 : ℝ) / 9) * (alpha + beta * t x) ^ 4 ≤
        rho x * ((alpha + beta * t x) / d x) ^ 4 := by
    intro x
    have hrho0 : 0 ≤ rho x := by linarith [hrlo x]
    have hresp := fourth_response_bounds b (t x) (d x)
      (alpha + beta * t x) (hb) (ht x) (hd x) (hl x) (hu x)
    calc
      ((1 : ℝ) / 9) * (alpha + beta * t x) ^ 4 ≤
          rho x * (alpha + beta * t x) ^ 4 :=
        mul_le_mul_of_nonneg_right (hrlo x) (by positivity)
      _ ≤ rho x * ((alpha + beta * t x) / d x) ^ 4 :=
        mul_le_mul_of_nonneg_left hresp.1 hrho0
  have hlower := integral_mono (hP4.const_mul ((1 : ℝ) / 9)) hiFull
    hfull_point
  rw [integral_const_mul] at hlower
  have hscaled := mul_le_mul_of_nonneg_left hfourth
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 9)
  have hscaled' : B ^ 2 / 9 ≤ ((1 : ℝ) / 9) *
      (∫ x, (alpha + beta * t x) ^ 4 ∂μ) := by
    calc
      B ^ 2 / 9 = ((1 : ℝ) / 9) * B ^ 2 := by ring
      _ ≤ ((1 : ℝ) / 9) *
          (∫ x, (alpha + beta * t x) ^ 4 ∂μ) := hscaled
  exact ⟨hupper, hscaled'.trans hlower⟩

theorem preserve_nonnegative_exterior_multiplier {x y z v w : ℝ}
    (hz : 0 ≤ z) (hxy : x ≤ y) (hvw : v ≤ w) :
    z * x ≤ z * y ∧ z * v ≤ z * w := by
  exact ⟨mul_le_mul_of_nonneg_left hxy hz,
    mul_le_mul_of_nonneg_left hvw hz⟩

theorem low_event_ratio_of_bounds
    {L Q F b C B q4 : ℝ}
    (hupper : L ≤ (b ^ 4 * C ^ 2 * B ^ 2) * Q)
    (hlower : B ^ 2 / 9 ≤ F)
    (hq4 : q4 = Q)
    (hq40 : 0 ≤ q4) :
    L ≤ (9 * b ^ 4 * C ^ 2 * q4) * F := by
  have hA0 : 0 ≤ 9 * b ^ 4 * C ^ 2 * q4 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hlower hA0
  have hmain : (b ^ 4 * C ^ 2 * B ^ 2) * Q ≤
      (9 * b ^ 4 * C ^ 2 * q4) * F := by
    rw [← hq4]
    calc
      (b ^ 4 * C ^ 2 * B ^ 2) * q4 =
          (9 * b ^ 4 * C ^ 2 * q4) * (B ^ 2 / 9) := by ring
      _ ≤ (9 * b ^ 4 * C ^ 2 * q4) * F := hscaled
  exact hupper.trans hmain

theorem affine_low_event_ratio
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t d rho theta : Ω → ℝ) (alpha beta b a C B q4 : ℝ)
    (hb : 0 < b) (ht : ∀ x, 0 < t x) (hd : ∀ x, 0 < d x)
    (hl : ∀ x, t x / b ≤ d x) (hu : ∀ x, d x ≤ 1)
    (hrlo : ∀ x, (1 : ℝ) / 9 ≤ rho x)
    (hrhi : ∀ x, rho x ≤ theta x)
    (hB : B = ∫ x, (alpha + beta * t x) ^ 2 ∂μ)
    (hC : 0 ≤ C)
    (hEval : ∀ x, (alpha + beta * t x) ^ 2 ≤ C * B)
    (hP2 : Integrable (fun x => (alpha + beta * t x) ^ 2) μ)
    (hP4 : Integrable (fun x => (alpha + beta * t x) ^ 4) μ)
    (hiLow : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4) μ)
    (hiFull : Integrable (fun x => rho x *
      ((alpha + beta * t x) / d x) ^ 4) μ)
    (hq4Int : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * theta x *
        (t x)⁻¹ ^ 4) μ)
    (hq4 : q4 = ∫ x, Set.indicator {x | t x < a}
      (fun _ => (1 : ℝ)) x * theta x * (t x)⁻¹ ^ 4 ∂μ) :
    (∫ x, Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4 ∂μ) ≤
      (9 * b ^ 4 * C ^ 2 * q4) *
        (∫ x, rho x * ((alpha + beta * t x) / d x) ^ 4 ∂μ) := by
  have hbounds := affine_low_event_suppression μ t d rho theta alpha beta b a C B
    hb ht hd hl hu hrlo hrhi hB hC hEval hP2 hP4 hiLow hiFull hq4Int
  have hq40 : 0 ≤ q4 := by
    rw [hq4]
    apply integral_nonneg
    intro x
    by_cases hxa : t x < a
    · have hmem : x ∈ {x | t x < a} := hxa
      change 0 ≤ Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x *
        theta x * (t x)⁻¹ ^ 4
      rw [Set.indicator_of_mem hmem]
      have hrho0 : 0 ≤ rho x := by linarith [hrlo x]
      have htheta0 : 0 ≤ theta x := hrho0.trans (hrhi x)
      positivity
    · have hmem : x ∉ {x | t x < a} := hxa
      change 0 ≤ Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x *
        theta x * (t x)⁻¹ ^ 4
      simp only [Set.indicator_of_notMem hmem, zero_mul, le_refl]
  exact low_event_ratio_of_bounds hbounds.1 hbounds.2 hq4 hq40

theorem affine_evaluation_bound_from_gram
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ) (alpha beta B : ℝ)
    (ht : Integrable t μ)
    (ht2 : Integrable (fun x => (t x) ^ 2) μ)
    (hdet : 0 < (∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2)
    (hgap : (1 / 20000 : ℝ) <
      ((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, (t x) ^ 2 ∂μ))
    (htb : ∀ x, t x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ))
    (hB : B = ∫ x, (alpha + beta * t x) ^ 2 ∂μ) :
    ∀ x, (alpha + beta * t x) ^ 2 ≤ 25000 * B := by
  have hEval := affine_evaluation_bound μ t alpha beta ht ht2 hdet hgap htb
  intro x
  simpa [hB] using hEval x

theorem affine_low_event_ratio_from_gram
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t d rho theta : Ω → ℝ) (alpha beta b a B q4 : ℝ)
    (hb : 0 < b) (hpos : ∀ x, 0 < t x) (hd : ∀ x, 0 < d x)
    (hl : ∀ x, t x / b ≤ d x) (hu : ∀ x, d x ≤ 1)
    (hrlo : ∀ x, (1 : ℝ) / 9 ≤ rho x)
    (hrhi : ∀ x, rho x ≤ theta x)
    (htInt : Integrable t μ)
    (ht2 : Integrable (fun x => (t x) ^ 2) μ)
    (hdet : 0 < (∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2)
    (hgap : (1 / 20000 : ℝ) <
      ((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, (t x) ^ 2 ∂μ))
    (htb : ∀ x, t x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ))
    (hB : B = ∫ x, (alpha + beta * t x) ^ 2 ∂μ)
    (hP2 : Integrable (fun x => (alpha + beta * t x) ^ 2) μ)
    (hP4 : Integrable (fun x => (alpha + beta * t x) ^ 4) μ)
    (hiLow : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4) μ)
    (hiFull : Integrable (fun x => rho x *
      ((alpha + beta * t x) / d x) ^ 4) μ)
    (hq4Int : Integrable (fun x =>
      Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * theta x *
        (t x)⁻¹ ^ 4) μ)
    (hq4 : q4 = ∫ x, Set.indicator {x | t x < a}
      (fun _ => (1 : ℝ)) x * theta x * (t x)⁻¹ ^ 4 ∂μ) :
    (∫ x, Set.indicator {x | t x < a} (fun _ => (1 : ℝ)) x * rho x *
        ((alpha + beta * t x) / d x) ^ 4 ∂μ) ≤
      (9 * b ^ 4 * 25000 ^ 2 * q4) *
        (∫ x, rho x * ((alpha + beta * t x) / d x) ^ 4 ∂μ) := by
  have hEval := affine_evaluation_bound_from_gram μ t alpha beta B
    htInt ht2 hdet hgap htb hB
  exact affine_low_event_ratio μ t d rho theta alpha beta b a 25000 B q4
    hb hpos hd hl hu hrlo hrhi hB (by norm_num) hEval hP2 hP4 hiLow hiFull
    hq4Int hq4

theorem normalized_eta_bound {q4 : ℝ}
    (hq4 : q4 < (7 : ℝ) / 10 ^ 18) :
    9 * (1 / 2 : ℝ) ^ 4 * 25000 ^ 2 * q4 <
      (1 : ℝ) / 400000000 := by
  nlinarith [hq4]

end
end RecognitionPhysics.Derivation.Foundation.WilsonAffineLowEvent
