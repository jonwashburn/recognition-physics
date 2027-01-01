import Mathlib

noncomputable section

namespace RecognitionPhysics.Masses.ReturnClockArithmetic

open scoped BigOperators

def delayWeight (h : ℝ) (k : ℕ) : ℝ := (1 - h) * h ^ k
def returnResponse (w h z : ℝ) : ℝ := w * z ^ 2 / (1 - h * z)

theorem geometric_weight (w h : ℝ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasSum (fun k : ℕ => w * h ^ k) (w / (1 - h)) := by
  have hn : ‖h‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hh0]
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hn).mul_left w

theorem delay_hasSum (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasSum (delayWeight h) 1 := by
  have hd : 1 - h ≠ 0 := by linarith
  simpa only [delayWeight, div_self hd] using
    geometric_weight (1 - h) h hh0 hh1

theorem return_response_hasSum (w h z : ℝ)
    (hz : 0 ≤ h * z) (hz1 : h * z < 1) :
    HasSum (fun k : ℕ => w * h ^ k * z ^ (k + 2)) (returnResponse w h z) := by
  convert geometric_weight (w * z ^ 2) (h * z) hz hz1 using 1
  · funext k
    rw [pow_add, mul_pow]
    ring

theorem delay_phase_classification (z e : ℂ) (hz : Complex.normSq z = 1) :
    (∀ k : ℕ, (z * e ^ k).re = 0) ↔ z.re = 0 ∧ e.im = 0 := by
  constructor
  · intro hall
    have h0 : z.re = 0 := by simpa using hall 0
    have h1 : z.im * e.im = 0 := by
      have ht := hall 1
      simp only [pow_one, Complex.mul_re, h0, zero_mul, zero_sub, neg_eq_zero] at ht
      exact ht
    have hi : z.im ≠ 0 := by
      intro hi
      simp only [Complex.normSq_apply, h0, hi, mul_zero, zero_add] at hz
      norm_num at hz
    exact ⟨h0, (mul_eq_zero.mp h1).resolve_left hi⟩
  · rintro ⟨h0, he⟩ k
    have her : e = (e.re : ℂ) := by
      apply Complex.ext <;> simp [he]
    rw [her, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h0,
      zero_mul, mul_zero, sub_zero]

theorem one_clock_impossible (z : ℂ) (hz : Complex.normSq z = 1) :
    ¬ (z.re = 0 ∧ (z * z).re = 0) := by
  rintro ⟨hr, hrr⟩
  rw [Complex.mul_re, hr] at hrr
  rw [Complex.normSq_apply, hr] at hz
  nlinarith

theorem real_unit_is_sign (e : ℂ) (he : Complex.normSq e = 1) (hi : e.im = 0) :
    e = 1 ∨ e = -1 := by
  rw [Complex.normSq_apply, hi] at he
  have hp : (e.re - 1) * (e.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · left
    have hr : e.re = 1 := by linarith
    apply Complex.ext <;> simp [hr, hi]
  · right
    have hr : e.re = -1 := by linarith
    apply Complex.ext <;> simp [hr, hi]

theorem imaginary_unit_is_quarter (z : ℂ) (hz : Complex.normSq z = 1)
    (hr : z.re = 0) : z = Complex.I ∨ z = -Complex.I := by
  rw [Complex.normSq_apply, hr] at hz
  have hp : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · left
    have hi : z.im = 1 := by linarith
    apply Complex.ext <;> simp [hr, hi]
  · right
    have hi : z.im = -1 := by linarith
    apply Complex.ext <;> simp [hr, hi]

theorem delay_phase_four_choices (z e : ℂ)
    (hz : Complex.normSq z = 1) (he : Complex.normSq e = 1)
    (hall : ∀ k : ℕ, (z * e ^ k).re = 0) :
    (z = Complex.I ∨ z = -Complex.I) ∧ (e = 1 ∨ e = -1) := by
  obtain ⟨h0, hi⟩ := (delay_phase_classification z e hz).mp hall
  exact ⟨imaginary_unit_is_quarter z hz h0, real_unit_is_sign e he hi⟩

theorem delayed_quarter_is_valid (e : ℂ) (he : e.im = 0) (k : ℕ) :
    (Complex.I * e ^ k).re = 0 :=
  (delay_phase_classification Complex.I e (by simp)).mpr ⟨by simp, he⟩ k

theorem averaged_native_phase (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasSum (fun k : ℕ => (delayWeight h k : ℂ) * Complex.I ^ (k + 1))
      (((1 - h : ℝ) : ℂ) * Complex.I / (1 - (h : ℂ) * Complex.I)) := by
  have hn : ‖(h : ℂ) * Complex.I‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh0,
      Complex.norm_I, mul_one] using hh1
  convert (hasSum_geometric_of_norm_lt_one hn).mul_left
    (((1 - h : ℝ) : ℂ) * Complex.I) using 1
  · funext k
    simp only [delayWeight, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, mul_pow, pow_succ]
    ring

theorem averaged_native_cross_term (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasSum (fun k : ℕ => delayWeight h k * (Complex.I ^ (k + 1)).re)
      (-(h * (1 - h)) / (1 + h ^ 2)) := by
  convert Complex.hasSum_re (averaged_native_phase h hh0 hh1) using 1
  · funext k
    simp
  · simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
    ring

theorem rotating_pair_weight (a b : ℝ) (k : ℕ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I ^ (k + 1)) =
      a ^ 2 + b ^ 2 + 2 * a * b * (Complex.I ^ (k + 1)).re := by
  have hz : Complex.normSq (Complex.I ^ (k + 1)) = 1 := by simp
  rw [Complex.normSq_apply] at hz ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, sub_zero]
  linear_combination b ^ 2 * hz

theorem averaged_native_pair_weight (a b h : ℝ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    HasSum (fun k : ℕ => delayWeight h k *
      Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I ^ (k + 1)))
      (a ^ 2 + b ^ 2 - 2 * a * b * h * (1 - h) / (1 + h ^ 2)) := by
  simp_rw [rotating_pair_weight]
  convert ((delay_hasSum h hh0 hh1).mul_left (a ^ 2 + b ^ 2)).add
    ((averaged_native_cross_term h hh0 hh1).mul_left (2 * a * b)) using 1
  · funext k
    ring
  · ring

theorem averaged_native_pair_strict_loss (a b h : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh0 : 0 < h) (hh1 : h < 1) :
    a ^ 2 + b ^ 2 - 2 * a * b * h * (1 - h) / (1 + h ^ 2) < a ^ 2 + b ^ 2 := by
  have hp : 0 < 2 * a * b * h * (1 - h) / (1 + h ^ 2) := by
    apply div_pos
    · exact mul_pos (by positivity) (sub_pos.mpr hh1)
    · positivity
  linarith

theorem response_not_constant_weight (w h : ℝ) (hw : w ≠ 0)
    (hh : 0 < h) (hh1 : h < 1) :
    ¬ ∃ c : ℝ, returnResponse w h 1 = c * w ∧
      returnResponse w h (1 / 2) = c * w * (1 / 2) ^ 2 := by
  rintro ⟨c, hc1, hc2⟩
  have hd : 1 - h ≠ 0 := by linarith
  unfold returnResponse at hc1 hc2
  norm_num at hc1 hc2
  have h1 : w = c * w * (1 - h) := (div_eq_iff hd).mp hc1
  have h2 : w * (1 / 4 : ℝ) = c * w * (1 / 4 : ℝ) * (1 - h / 2) := by
    apply (div_eq_iff (by linarith : 1 - h / 2 ≠ 0)).mp
    convert hc2 using 1
    ring
  have hz : c * w * h = 0 := by nlinarith
  have hc : c = 0 := by
    rcases mul_eq_zero.mp hz with hc | hz
    · exact (mul_eq_zero.mp hc).resolve_right hw
    · exact False.elim (hh.ne' hz)
  rw [hc, zero_mul, zero_mul] at h1
  exact hw h1

theorem record_phase_cancels {n : Type*} [Fintype n]
    (K O : Matrix n n ℂ) (u : ℂ) (hu : Complex.normSq u = 1) :
    (u • K).conjTranspose * O * (u • K) = K.conjTranspose * O * K := by
  have hc : u * star u = 1 := by
    simpa only [hu, Complex.ofReal_one] using Complex.mul_conj u
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc, one_smul]

theorem return_profile_on_target {S : Type*} (A : Set S) (p q av : S → ℝ)
    (hp : ∀ s, 0 < p s)
    (hq : ∀ s ∈ A, q s = 1)
    (hav : ∀ s, av s ≤ 1)
    (hoff : ∀ s ∉ A, av s = q s)
    (hsq : Summable (fun s => p s * q s))
    (hsa : Summable (fun s => p s * av s))
    (hstationary : (∑' s, p s * av s) = ∑' s, p s * q s)
    (s : S) (hs : s ∈ A) : av s = 1 := by
  classical
  have hsum := hsq.sub hsa
  have ht : (∑' t, (p t * q t - p t * av t)) = 0 := by
    rw [hsq.tsum_sub hsa, hstationary, sub_self]
  have hn (t : S) : 0 ≤ p t * q t - p t * av t := by
    by_cases ht : t ∈ A
    · rw [hq t ht]
      nlinarith [hp t, hav t]
    · rw [hoff t ht, sub_self]
  have hb := hsum.le_tsum s (fun t _ => hn t)
  rw [ht, hq s hs] at hb
  nlinarith [hp s, hav s]

end RecognitionPhysics.Masses.ReturnClockArithmetic
