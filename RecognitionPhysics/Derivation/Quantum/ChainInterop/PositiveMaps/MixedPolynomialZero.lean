import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PlaneZero

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Complex

theorem exists_zero_of_circle_close (f : C(ℂ, ℂ)) (R a : ℝ)
    (hclose : ∀ t : ℝ, ‖f ((R : ℂ) * (Circle.exp t : ℂ)) -
      (a : ℂ) * (Circle.exp t : ℂ)‖ < a) : ∃ z, f z = 0 := by
  apply exists_zero_of_outward_circle f R
  intro t
  let u := Circle.exp t
  have hu : star (u : ℂ) * (u : ℂ) = 1 := by
    rw [mul_comm]
    simp [Complex.mul_conj]
  have he : star (u : ℂ) * ((a : ℂ) * (u : ℂ) - f ((R : ℂ) * (u : ℂ))) =
      (a : ℂ) - star (u : ℂ) * f ((R : ℂ) * (u : ℂ)) := by
    calc
      _ = (a : ℂ) * (star (u : ℂ) * (u : ℂ)) -
          star (u : ℂ) * f ((R : ℂ) * (u : ℂ)) := by ring
      _ = _ := by rw [hu]; ring
  have hb := Complex.re_le_norm (star (u : ℂ) *
    ((a : ℂ) * (u : ℂ) - f ((R : ℂ) * (u : ℂ))))
  rw [he] at hb
  have hn : ‖star (u : ℂ) * ((a : ℂ) * (u : ℂ) -
      f ((R : ℂ) * (u : ℂ)))‖ =
      ‖f ((R : ℂ) * (u : ℂ)) - (a : ℂ) * (u : ℂ)‖ := by
    rw [norm_mul, norm_star, Circle.norm_coe, one_mul, norm_sub_rev]
  have hn' := hn
  rw [he] at hn'
  rw [hn'] at hb
  simp only [Complex.sub_re, Complex.ofReal_re] at hb
  have hc := hclose t
  change ‖f ((R : ℂ) * (u : ℂ)) - (a : ℂ) * (u : ℂ)‖ < a at hc
  change 0 < (star (u : ℂ) * f ((R : ℂ) * (u : ℂ))).re
  linarith

theorem exists_zero_of_quadratic_remainder (f : C(ℂ, ℂ)) (K : ℝ)
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z - z ^ 2 * star z‖ ≤ K * ‖z‖ ^ 2) :
    ∃ z, f z = 0 := by
  let R : ℝ := |K| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; have := abs_nonneg K; linarith
  have hKR : K < R := by dsimp [R]; have := le_abs_self K; linarith
  apply exists_zero_of_circle_close f R (R ^ 3)
  intro t
  let u := Circle.exp t
  have hu : (u : ℂ) * star (u : ℂ) = 1 := by
    simp [Complex.mul_conj]
  have hz : ‖(R : ℂ) * (u : ℂ)‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Circle.norm_coe, mul_one]
  have hl : ((R : ℂ) * (u : ℂ)) ^ 2 * star ((R : ℂ) * (u : ℂ)) =
      ((R ^ 3 : ℝ) : ℂ) * (u : ℂ) := by
    rw [star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    calc
      _ = (R : ℂ) ^ 3 * (u : ℂ) * ((u : ℂ) * star (u : ℂ)) := by
        simp only [Complex.star_def]; ring
      _ = _ := by rw [hu]; ring
  have he := hb ((R : ℂ) * (u : ℂ)) (by rw [hz]; exact hR1)
  rw [hl, hz] at he
  change ‖f ((R : ℂ) * (u : ℂ)) - ((R ^ 3 : ℝ) : ℂ) * (u : ℂ)‖ < R ^ 3
  apply lt_of_le_of_lt he
  calc
    K * R ^ 2 < R * R ^ 2 := mul_lt_mul_of_pos_right hKR (sq_pos_of_pos hR)
    _ = R ^ 3 := by ring

theorem mixed_cubic_has_zero (a b c d e : ℂ) :
    ∃ z : ℂ, z ^ 2 * star z + a * z ^ 2 + b * z * star z + c * z + d * star z + e = 0 := by
  let f : C(ℂ, ℂ) :=
    ⟨fun z => z ^ 2 * star z + a * z ^ 2 + b * z * star z + c * z + d * star z + e,
      by fun_prop⟩
  apply exists_zero_of_quadratic_remainder f (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖)
  intro z hz
  have hr : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  have heq : f z - z ^ 2 * star z =
      a * z ^ 2 + b * z * star z + c * z + d * star z + e := by dsimp [f]; ring
  rw [heq]
  calc
    _ ≤ ‖a * z ^ 2 + b * z * star z + c * z + d * star z‖ + ‖e‖ := norm_add_le _ _
    _ ≤ (‖a * z ^ 2 + b * z * star z + c * z‖ + ‖d * star z‖) + ‖e‖ :=
      by have := norm_add_le (a * z ^ 2 + b * z * star z + c * z) (d * star z); linarith
    _ ≤ ((‖a * z ^ 2 + b * z * star z‖ + ‖c * z‖) + ‖d * star z‖) + ‖e‖ :=
      by have := norm_add_le (a * z ^ 2 + b * z * star z) (c * z); linarith
    _ ≤ (((‖a * z ^ 2‖ + ‖b * z * star z‖) + ‖c * z‖) + ‖d * star z‖) + ‖e‖ :=
      by have := norm_add_le (a * z ^ 2) (b * z * star z); linarith
    _ = ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ ^ 2 + ‖c‖ * ‖z‖ + ‖d‖ * ‖z‖ + ‖e‖ := by
      simp only [norm_mul, norm_pow, norm_star]; ring
    _ ≤ ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ ^ 2 + ‖c‖ * ‖z‖ ^ 2 +
        ‖d‖ * ‖z‖ ^ 2 + ‖e‖ * ‖z‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg c),
        mul_le_mul_of_nonneg_left hr (norm_nonneg d),
        mul_le_mul_of_nonneg_left h1 (norm_nonneg e)]
    _ = _ := by ring

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
