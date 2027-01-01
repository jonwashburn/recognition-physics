import RecognitionPhysics.Derivation.Foundation.AtomicForms

namespace RecognitionPhysics.Derivation.Foundation.HydrogenFieldReg

open AtomicForms

noncomputable section

def sReg (ε : ℝ) (x : Space 3) : ℝ := Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

def uReg (ε : ℝ) (i : Fin 3) (x : Space 3) : ℝ := x i / sReg ε x

abbrev e (i : Fin 3) : Space 3 := EuclideanSpace.single i 1

theorem sReg_pos {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) : 0 < sReg ε x := by
  unfold sReg
  apply Real.sqrt_pos.mpr
  have : 0 < ε ^ 2 := by positivity
  positivity

theorem sReg_sq {ε : ℝ} (x : Space 3) : sReg ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := by
  unfold sReg
  rw [Real.sq_sqrt (by positivity)]

theorem coord_add_line (x : Space 3) (i : Fin 3) (t : ℝ) : (x + t • e i) i = x i + t := by
  simp [e, EuclideanSpace.single_apply]

theorem norm_add_line_sq (x : Space 3) (i : Fin 3) (t : ℝ) :
    ‖x + t • e i‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
    EuclideanSpace.norm_single]
  simp only [one_mul, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  simp
  ring

theorem norm_sq_eq_sum (x : Space 3) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem hasDerivAt_uReg_line {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) (x : Space 3) :
    HasDerivAt (fun t : ℝ => uReg ε i (x + t • e i))
      (1 / sReg ε x - x i ^ 2 / sReg ε x ^ 3) 0 := by
  have hs := sReg_pos hε x
  have hq : ∀ t : ℝ, ‖x + t • e i‖ ^ 2 + ε ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2 := by
    intro t; rw [norm_add_line_sq]
  have hfun : (fun t : ℝ => uReg ε i (x + t • e i)) =
      fun t : ℝ => (x i + t) / Real.sqrt (‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2) := by
    funext t
    simp only [uReg, sReg, coord_add_line, hq]
  have hq0 : 0 < ‖x‖ ^ 2 + 2 * 0 * x i + 0 ^ 2 + ε ^ 2 := by
    have : 0 < ε ^ 2 := by positivity
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  have hpoly : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2) (2 * x i) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const (x i)
    have h2 := hasDerivAt_pow 2 (0 : ℝ)
    have h3 := ((h1.const_add (‖x‖ ^ 2)).add h2).add_const (ε ^ 2)
    convert h3 using 1
    simp
  have hsq := hpoly.sqrt hq0.ne'
  have hnum : HasDerivAt (fun t : ℝ => x i + t) 1 0 := (hasDerivAt_id' 0).const_add (x i)
  have hsq0 : Real.sqrt (‖x‖ ^ 2 + 2 * 0 * x i + 0 ^ 2 + ε ^ 2) = sReg ε x := by
    simp [sReg]
  have hdiv := hnum.div hsq (by rw [hsq0]; exact hs.ne')
  have key : HasDerivAt
      (fun t : ℝ => (x i + t) / Real.sqrt (‖x‖ ^ 2 + 2 * t * x i + t ^ 2 + ε ^ 2))
      (1 / sReg ε x - x i ^ 2 / sReg ε x ^ 3) 0 := by
    convert hdiv using 1
    rw [hsq0]
    simp only [add_zero]
    field_simp
    try ring
  exact key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun hfun t)

theorem lineDeriv_uReg {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) (x : Space 3) :
    lineDeriv ℝ (uReg ε i) x (e i) = 1 / sReg ε x - x i ^ 2 / sReg ε x ^ 3 :=
  (hasDerivAt_uReg_line hε i x).deriv

theorem div_uReg {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) :
    ∑ i, lineDeriv ℝ (uReg ε i) x (e i) = 3 / sReg ε x - ‖x‖ ^ 2 / sReg ε x ^ 3 := by
  simp only [lineDeriv_uReg hε, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, norm_sq_eq_sum, Finset.sum_div]
  push_cast
  ring

theorem div_uReg_ge {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) :
    2 / sReg ε x ≤ ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := by
  rw [div_uReg hε]
  have hs := sReg_pos hε x
  have hsq := sReg_sq (ε := ε) x
  have hr : ‖x‖ ^ 2 ≤ sReg ε x ^ 2 := by rw [hsq]; nlinarith [sq_nonneg ε]
  have h3 : ‖x‖ ^ 2 / sReg ε x ^ 3 ≤ 1 / sReg ε x := by
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  have : 3 / sReg ε x = 2 / sReg ε x + 1 / sReg ε x := by ring
  linarith

theorem uReg_sq_sum_le {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) : ∑ i, uReg ε i x ^ 2 ≤ 1 := by
  have hs := sReg_pos hε x
  have hsum : ∑ i, uReg ε i x ^ 2 = ‖x‖ ^ 2 / sReg ε x ^ 2 := by
    simp only [uReg, div_pow, ← Finset.sum_div, norm_sq_eq_sum]
  rw [hsum, div_le_one (by positivity), sReg_sq]
  nlinarith [sq_nonneg ε]

end

end RecognitionPhysics.Derivation.Foundation.HydrogenFieldReg
