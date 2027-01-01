import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.HylleraasPlanar

open MeasureTheory Set

noncomputable section

def half : Set (Fin 2 → ℝ) := {p | 0 < p 1}

def tri (a : ℝ) : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ |a - q 0| < q 1 ∧ q 1 < a + q 0}

def hylMap (a : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (p 0 ^ 2 + p 1 ^ 2), Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2)]

theorem hylMap_zero (a : ℝ) (p : Fin 2 → ℝ) : hylMap a p 0 = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := rfl
theorem hylMap_one (a : ℝ) (p : Fin 2 → ℝ) :
    hylMap a p 1 = Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2) := rfl

theorem r2_pos {p : Fin 2 → ℝ} (hp : p ∈ half) : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  have : 0 < p 1 := hp
  apply Real.sqrt_pos.mpr; positivity

theorem u_pos (a : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ half) :
    0 < Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2) := by
  have : 0 < p 1 := hp
  apply Real.sqrt_pos.mpr; positivity

theorem hylMap_injOn {a : ℝ} (ha : 0 < a) : InjOn (hylMap a) half := by
  intro p hp q hq hpq
  have h0 := congrFun hpq 0
  have h1 := congrFun hpq 1
  simp only [hylMap_zero, hylMap_one] at h0 h1
  have e0 := congrArg (· ^ 2) h0
  have e1 := congrArg (· ^ 2) h1
  simp only at e0 e1
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at e0 e1
  have hx : p 0 = q 0 := by nlinarith
  have hp1 : 0 < p 1 := hp
  have hq1 : 0 < q 1 := hq
  have hy : p 1 = q 1 := by
    have : p 1 ^ 2 = q 1 ^ 2 := by rw [hx] at e0; linarith
    nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 1 + q 1)]
  funext i
  fin_cases i
  · exact hx
  · exact hy

theorem hylMap_mem_tri {a : ℝ} (ha : 0 < a) {p : Fin 2 → ℝ} (hp : p ∈ half) :
    hylMap a p ∈ tri a := by
  have hp1 : 0 < p 1 := hp
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2) with hr
  set u := Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2) with hu
  have hr0 : 0 < r := r2_pos hp
  have hu0 : 0 < u := u_pos a hp
  have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hu2 : u ^ 2 = (a - p 0) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hrp : p 0 < r := by nlinarith [sq_nonneg (p 0), sq_abs (p 0)]
  have hrn : -p 0 < r := by nlinarith
  refine ⟨hr0, ?_, ?_⟩
  · simp only [hylMap_zero, hylMap_one]
    rw [← hr, ← hu, abs_lt]
    constructor <;> nlinarith
  · simp only [hylMap_zero, hylMap_one]
    rw [← hr, ← hu]
    nlinarith

theorem tri_subset_image {a : ℝ} (ha : 0 < a) : tri a ⊆ hylMap a '' half := by
  rintro q ⟨hq0, hq1, hq2⟩
  rw [abs_lt] at hq1
  set x := (q 0 ^ 2 - q 1 ^ 2 + a ^ 2) / (2 * a) with hx
  have hdisc : 0 < q 0 ^ 2 - x ^ 2 := by
    have key : q 0 ^ 2 - x ^ 2 =
        ((q 1 ^ 2 - (a - q 0) ^ 2) * ((a + q 0) ^ 2 - q 1 ^ 2)) / (4 * a ^ 2) := by
      rw [hx]; field_simp; ring
    rw [key]
    apply div_pos _ (by positivity)
    apply mul_pos
    · nlinarith
    · nlinarith
  refine ⟨![x, Real.sqrt (q 0 ^ 2 - x ^ 2)], Real.sqrt_pos.mpr hdisc, ?_⟩
  have hs : Real.sqrt (q 0 ^ 2 - x ^ 2) ^ 2 = q 0 ^ 2 - x ^ 2 := Real.sq_sqrt hdisc.le
  have hq1pos : 0 < q 1 := by linarith [hq1.1, hq1.2]
  funext i
  fin_cases i
  · show hylMap a ![x, Real.sqrt (q 0 ^ 2 - x ^ 2)] 0 = q 0
    rw [hylMap_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hs, show x ^ 2 + (q 0 ^ 2 - x ^ 2) = q 0 ^ 2 by ring, Real.sqrt_sq hq0.le]
  · show hylMap a ![x, Real.sqrt (q 0 ^ 2 - x ^ 2)] 1 = q 1
    rw [hylMap_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hs, show (a - x) ^ 2 + (q 0 ^ 2 - x ^ 2) = q 1 ^ 2 by rw [hx]; field_simp; ring,
      Real.sqrt_sq hq1pos.le]

theorem hylMap_image {a : ℝ} (ha : 0 < a) : hylMap a '' half = tri a := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hylMap_mem_tri ha hp
  · exact tri_subset_image ha

def jac (a : ℝ) (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2);
    (p 0 - a) / Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2), p 1 / Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2)]

def hylDeriv (a : ℝ) (p : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (jac a p))

theorem hylMap_hasFDerivAt (a : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ half) :
    HasFDerivAt (hylMap a) (hylDeriv a p) p := by
  have hr := r2_pos hp
  have hu := u_pos a hp
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have hq := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).pow 2)
    have hp1 : 0 < p 1 := hp
    have hs := hq.sqrt (by simp only [Pi.add_apply]; positivity)
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hylDeriv, jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    try ring
  · have hq := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).const_sub a).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p).pow 2)
    have hp1 : 0 < p 1 := hp
    have hs := hq.sqrt (by simp only [Pi.add_apply]; positivity)
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hylDeriv, jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    try ring

theorem hylMap_det (a : ℝ) {p : Fin 2 → ℝ} (hp : p ∈ half) :
    (hylDeriv a p).det =
      a * p 1 / (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * Real.sqrt ((a - p 0) ^ 2 + p 1 ^ 2)) := by
  have hr := r2_pos hp
  have hu := u_pos a hp
  rw [ContinuousLinearMap.det, hylDeriv, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_two]
  simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  ring

theorem half_measurable : MeasurableSet half :=
  measurableSet_lt measurable_const (measurable_pi_apply 1)

theorem planar_formula {a : ℝ} (ha : 0 < a) (G : (Fin 2 → ℝ) → ℝ) :
    ∫ q in tri a, q 0 * q 1 * G q = a * ∫ p in half, p 1 * G (hylMap a p) := by
  rw [← hylMap_image ha, integral_image_eq_integral_abs_det_fderiv_smul volume half_measurable
    (fun p hp => (hylMap_hasFDerivAt a hp).hasFDerivWithinAt) (hylMap_injOn ha)]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun half_measurable
  intro p hp
  have hr := r2_pos hp
  have hu := u_pos a hp
  have hp1 : 0 < p 1 := hp
  show |(hylDeriv a p).det| • (hylMap a p 0 * hylMap a p 1 * G (hylMap a p)) =
    a * (p 1 * G (hylMap a p))
  rw [hylMap_det a hp, smul_eq_mul, hylMap_zero, hylMap_one,
    abs_of_pos (by positivity)]
  field_simp

end

end RecognitionPhysics.Derivation.Foundation.HylleraasPlanar
