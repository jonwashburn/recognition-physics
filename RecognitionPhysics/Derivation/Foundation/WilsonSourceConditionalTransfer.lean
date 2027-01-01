import RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open scoped InnerProductSpace BigOperators
open MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def update (A : E →ₗ[ℝ] E) (z : E) (c : ℝ) : E →ₗ[ℝ] E where
  toFun x := A x + (c * ⟪z, x⟫_ℝ) • z
  map_add' x y := by simp [inner_add_right, mul_add, add_smul]; abel
  map_smul' a x := by
    simp [inner_smul_right, mul_smul, smul_add]
    exact smul_comm c a _

omit [FiniteDimensional ℝ E] in
theorem update_apply (A : E →ₗ[ℝ] E) (z x : E) (c : ℝ) :
    update A z c x = A x + (c * ⟪z, x⟫_ℝ) • z := rfl

omit [FiniteDimensional ℝ E] in
theorem quadratic_update (A : E →ₗ[ℝ] E) (z x : E) (c : ℝ) :
    quadratic (update A z c) x = quadratic A x + c * ⟪z, x⟫_ℝ ^ 2 := by
  simp only [quadratic, update_apply, inner_add_right, inner_smul_right]
  rw [real_inner_comm x z]
  ring

omit [FiniteDimensional ℝ E] in

theorem diagonal_coordinate_dominance {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℝ] E) (coordinates : E → ι → ℝ) (weights : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i)
    (hdiag : ∀ x, quadratic A x = ∑ i, weights i * (coordinates x i) ^ 2)
    (j : ι) (z : E) (hz : ∀ x, ⟪z, x⟫_ℝ = coordinates x j) (x : E) :
    weights j * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x := by
  rw [hz, hdiag]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (Finset.mem_univ j)

theorem inverse_coordinate_bounds (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z : E) (b : ℝ)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x) :
    0 ≤ ⟪z, inverse A hA z⟫_ℝ ∧ b * ⟪z, inverse A hA z⟫_ℝ ≤ 1 := by
  have he : quadratic A (inverse A hA z) = ⟪z, inverse A hA z⟫_ℝ := by
    rw [quadratic, inverse_equation, real_inner_comm]
  have hn := quadratic_nonneg A hA (inverse A hA z)
  have hh := hdom (inverse A hA z)
  rw [he] at hn hh
  refine ⟨hn, ?_⟩
  by_cases hz : ⟪z, inverse A hA z⟫_ℝ = 0
  · simp [hz]
  · have hp : 0 < ⟪z, inverse A hA z⟫_ℝ := lt_of_le_of_ne hn (Ne.symm hz)
    nlinarith

omit [FiniteDimensional ℝ E] in
theorem update_strict_positive (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z : E) (b t : ℝ) (ht : 0 < t)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x) :
    StrictPositive (update A z (t - b)) := by
  intro x hx
  rw [quadratic_update]
  by_cases hz : ⟪z, x⟫_ℝ = 0
  · simpa [hz] using hA x hx
  · have hp := mul_pos ht (sq_pos_of_ne_zero hz)
    have hh := hdom x
    nlinarith

def denominator (b t r : ℝ) : ℝ := 1 + (t - b) * r

theorem denominator_bounds (b t r : ℝ) (hb : 0 < b) (ht : 0 < t)
    (htb : t ≤ b) (hr : 0 ≤ r) (hbr : b * r ≤ 1) :
    0 < denominator b t r ∧ t / b ≤ denominator b t r ∧
      denominator b t r ≤ 1 := by
  have hp := mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hbr)
  have hl : t / b ≤ denominator b t r := by
    apply (div_le_iff₀ hb).mpr
    dsimp [denominator]
    nlinarith
  refine ⟨(div_pos ht hb).trans_le hl, hl, ?_⟩
  dsimp [denominator]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htb) hr]

theorem inverse_update (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h : E) (c : ℝ) (hnew : StrictPositive (update A z c))
    (hd : 1 + c * ⟪z, inverse A hA z⟫_ℝ ≠ 0) :
    inverse (update A z c) hnew h =
      inverse A hA h - (c * ⟪z, inverse A hA h⟫_ℝ /
        (1 + c * ⟪z, inverse A hA z⟫_ℝ)) • inverse A hA z := by
  symm
  apply inverse_unique
  rw [update_apply]
  simp only [map_sub, map_smul, inverse_equation,
    inner_sub_right, inner_smul_right]
  have hc : c * (⟪z, inverse A hA h⟫_ℝ -
      (c * ⟪z, inverse A hA h⟫_ℝ / (1 + c * ⟪z, inverse A hA z⟫_ℝ)) *
        ⟪z, inverse A hA z⟫_ℝ) =
      c * ⟪z, inverse A hA h⟫_ℝ / (1 + c * ⟪z, inverse A hA z⟫_ℝ) := by
    field_simp
    ring
  rw [hc]
  exact sub_add_cancel _ _

theorem diagonal_response (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h : E) (c : ℝ) (hnew : StrictPositive (update A z c))
    (hd : 1 + c * ⟪z, inverse A hA z⟫_ℝ ≠ 0) :
    ⟪z, inverse (update A z c) hnew h⟫_ℝ =
      ⟪z, inverse A hA h⟫_ℝ / (1 + c * ⟪z, inverse A hA z⟫_ℝ) := by
  rw [inverse_update A hA z h c hnew hd, inner_sub_right, inner_smul_right]
  field_simp
  ring

theorem native_diagonal_response (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h : E) (b t : ℝ) (hb : 0 < b) (ht : 0 < t) (htb : t ≤ b)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x) :
    let hnew := update_strict_positive A hA z b t ht hdom
    let d := denominator b t ⟪z, inverse A hA z⟫_ℝ
    t / b ≤ d ∧ d ≤ 1 ∧
      ⟪z, inverse (update A z (t - b)) hnew h⟫_ℝ =
        ⟪z, inverse A hA h⟫_ℝ / d := by
  intro hnew d
  have hr := inverse_coordinate_bounds A hA z b hdom
  have hd := denominator_bounds b t _ hb ht htb hr.1 hr.2
  exact ⟨hd.2.1, hd.2.2, diagonal_response A hA z h (t-b) hnew hd.1.ne'⟩

theorem fourth_response_bounds (b t d v : ℝ) (hb : 0 < b) (ht : 0 < t)
    (hd : 0 < d) (hl : t / b ≤ d) (hu : d ≤ 1) :
    v ^ 4 ≤ (v / d) ^ 4 ∧ (v / d) ^ 4 ≤ b ^ 4 * v ^ 4 * (t⁻¹) ^ 4 := by
  have hu4 : d ^ 4 ≤ 1 := by nlinarith [pow_le_pow_left₀ hd.le hu 4]
  have hv : 0 ≤ v ^ 4 := by positivity
  constructor
  · rw [div_pow]
    exact (le_div_iff₀ (pow_pos hd 4)).mpr (by nlinarith)
  · have hbd : t ≤ b * d := by nlinarith [(div_le_iff₀ hb).mp hl]
    have hi : 1 / d ≤ b / t := (div_le_div_iff₀ hd ht).mpr (by nlinarith)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / d) hi 4
    calc
      (v / d) ^ 4 = v ^ 4 * (1 / d) ^ 4 := by ring
      _ ≤ v ^ 4 * (b / t) ^ 4 := mul_le_mul_of_nonneg_left hp hv
      _ = b ^ 4 * v ^ 4 * (t⁻¹) ^ 4 := by simp only [div_eq_mul_inv, mul_pow]; ring

theorem conditional_fourth_pointwise (b t d v rho theta : ℝ)
    (hb : 0 < b) (ht : 0 < t) (hd : 0 < d) (hl : t / b ≤ d) (hu : d ≤ 1)
    (hrlo : (1 : ℝ)/9 ≤ rho) (hrhi : rho ≤ theta) :
    rho * (v/d)^4 ≤ (b^4*v^4) * (theta * (t⁻¹)^4) ∧
      (v^4/9) * t^2 ≤ rho * t^2 * (v/d)^4 := by
  have hv : 0 ≤ v ^ 4 := by positivity
  have hr : 0 ≤ rho := by linarith
  have ht0 : 0 ≤ theta := hr.trans hrhi
  have h := fourth_response_bounds b t d v hb ht hd hl hu
  constructor
  · calc
      rho * (v/d)^4 ≤ theta * (v/d)^4 := mul_le_mul_of_nonneg_right hrhi (by positivity)
      _ ≤ theta * (b^4*v^4*(t⁻¹)^4) := mul_le_mul_of_nonneg_left h.2 ht0
      _ = _ := by ring
  · have h1 := mul_le_mul_of_nonneg_right hrlo (show 0 ≤ t^2*v^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ rho*t^2 by positivity)
    nlinarith

theorem conditional_fourth_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (b v : ℝ) (t d rho theta : Ω → ℝ)
    (hb : 0 < b) (ht : ∀ x, 0 < t x) (hd : ∀ x, 0 < d x)
    (hl : ∀ x, t x / b ≤ d x) (hu : ∀ x, d x ≤ 1)
    (hrlo : ∀ x, (1:ℝ)/9 ≤ rho x) (hrhi : ∀ x, rho x ≤ theta x)
    (hiu : Integrable (fun x => rho x * (v / d x)^4) μ)
    (hiw : Integrable (fun x => rho x * t x^2 * (v / d x)^4) μ)
    (hiq : Integrable (fun x => theta x * ((t x)⁻¹)^4) μ)
    (him : Integrable (fun x => t x^2) μ)
    (hm : 0 < ∫ x, t x^2 ∂μ) :
    (∫ x, rho x * (v/d x)^4 ∂μ) ≤
      (9*b^4*(∫ x, theta x*((t x)⁻¹)^4 ∂μ)/(∫ x, t x^2 ∂μ)) *
        (∫ x, rho x*t x^2*(v/d x)^4 ∂μ) := by
  have hp x := conditional_fourth_pointwise b (t x) (d x) v (rho x) (theta x)
    hb (ht x) (hd x) (hl x) (hu x) (hrlo x) (hrhi x)
  have hupper := integral_mono hiu (hiq.const_mul (b^4*v^4)) (fun x => (hp x).1)
  have hlower := integral_mono (him.const_mul (v^4/9)) hiw (fun x => (hp x).2)
  rw [integral_const_mul] at hupper hlower
  have hq : 0 ≤ ∫ x, theta x*((t x)⁻¹)^4 ∂μ := by
    apply integral_nonneg
    intro x
    have : 0 ≤ theta x := by linarith [hrlo x, hrhi x]
    positivity
  have hc : 0 ≤ 9*b^4*(∫ x, theta x*((t x)⁻¹)^4 ∂μ)/(∫ x, t x^2 ∂μ) :=
    div_nonneg (by positivity) hm.le
  have hmul := mul_le_mul_of_nonneg_left hlower hc
  have he : (9*b^4*(∫ x, theta x*((t x)⁻¹)^4 ∂μ)/(∫ x, t x^2 ∂μ)) *
      ((v^4/9)*(∫ x, t x^2 ∂μ)) =
      (b^4*v^4)*(∫ x, theta x*((t x)⁻¹)^4 ∂μ) := by
    field_simp
  rw [he] at hmul
  exact hupper.trans hmul

def nativeResponse (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (z h : E) (b t : ℝ) (ht : 0 < t)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x) : ℝ :=
  ⟪z, inverse (update A z (t-b)) (update_strict_positive A hA z b t ht hdom) h⟫_ℝ

theorem native_conditional_fourth_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (z h : E)
    (b : ℝ) (t rho theta : Ω → ℝ) (hb : 0 < b)
    (ht : ∀ x, 0 < t x) (htb : ∀ x, t x ≤ b)
    (hdom : ∀ x, b * ⟪z, x⟫_ℝ ^ 2 ≤ quadratic A x)
    (hrlo : ∀ x, (1:ℝ)/9 ≤ rho x) (hrhi : ∀ x, rho x ≤ theta x)
    (hiu : Integrable (fun x => rho x *
      (nativeResponse A hA z h b (t x) (ht x) hdom)^4) μ)
    (hiw : Integrable (fun x => rho x * t x^2 *
      (nativeResponse A hA z h b (t x) (ht x) hdom)^4) μ)
    (hiq : Integrable (fun x => theta x * ((t x)⁻¹)^4) μ)
    (him : Integrable (fun x => t x^2) μ) (hm : 0 < ∫ x, t x^2 ∂μ) :
    (∫ x, rho x * (nativeResponse A hA z h b (t x) (ht x) hdom)^4 ∂μ) ≤
      (9*b^4*(∫ x, theta x*((t x)⁻¹)^4 ∂μ)/(∫ x, t x^2 ∂μ)) *
      (∫ x, rho x*t x^2*(nativeResponse A hA z h b (t x) (ht x) hdom)^4 ∂μ) := by
  let v := ⟪z, inverse A hA h⟫_ℝ
  let d := fun x => denominator b (t x) ⟪z, inverse A hA z⟫_ℝ
  have hr := inverse_coordinate_bounds A hA z b hdom
  have hd x := denominator_bounds b (t x) _ hb (ht x) (htb x) hr.1 hr.2
  have he x : nativeResponse A hA z h b (t x) (ht x) hdom = v / d x :=
    (native_diagonal_response A hA z h b (t x) hb (ht x) (htb x) hdom).2.2
  simp_rw [he] at hiu hiw ⊢
  exact conditional_fourth_transfer μ b v t d rho theta hb ht
    (fun x => (hd x).1) (fun x => (hd x).2.1) (fun x => (hd x).2.2)
    hrlo hrhi hiu hiw hiq him hm

end
end RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
