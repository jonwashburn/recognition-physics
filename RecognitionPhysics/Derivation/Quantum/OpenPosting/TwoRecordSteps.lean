import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

def stepFirst (c s : ℝ) (z₁ z₂ x y : ℂ) : ℂ :=
  ((c : ℂ) ^ 2 * z₁ + (s : ℂ) ^ 2 * z₂) * x + (c : ℂ) * (s : ℂ) * (z₁ - z₂) * y

def stepSecond (c s : ℝ) (z₁ z₂ x y : ℂ) : ℂ :=
  (c : ℂ) * (s : ℂ) * (z₁ - z₂) * x + ((s : ℂ) ^ 2 * z₁ + (c : ℂ) ^ 2 * z₂) * y

theorem rot_normSq (c s : ℝ) (a b : ℂ) :
    Complex.normSq ((c : ℂ) * a - (s : ℂ) * b) + Complex.normSq ((s : ℂ) * a + (c : ℂ) * b) =
      (c ^ 2 + s ^ 2) * (Complex.normSq a + Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring

theorem rot_normSq' (c s : ℝ) (x y : ℂ) :
    Complex.normSq ((c : ℂ) * x + (s : ℂ) * y) + Complex.normSq (-(s : ℂ) * x + (c : ℂ) * y) =
      (c ^ 2 + s ^ 2) * (Complex.normSq x + Complex.normSq y) := by
  simp only [Complex.normSq_apply, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

theorem step_keeps_squares (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z₁ z₂ x y : ℂ)
    (h₁ : Complex.normSq z₁ = 1) (h₂ : Complex.normSq z₂ = 1) :
    Complex.normSq (stepFirst c s z₁ z₂ x y) + Complex.normSq (stepSecond c s z₁ z₂ x y) =
      Complex.normSq x + Complex.normSq y := by
  have e1 : stepFirst c s z₁ z₂ x y =
      (c : ℂ) * (z₁ * ((c : ℂ) * x + (s : ℂ) * y)) - (s : ℂ) * (z₂ * (-(s : ℂ) * x + (c : ℂ) * y)) := by
    unfold stepFirst; ring
  have e2 : stepSecond c s z₁ z₂ x y =
      (s : ℂ) * (z₁ * ((c : ℂ) * x + (s : ℂ) * y)) + (c : ℂ) * (z₂ * (-(s : ℂ) * x + (c : ℂ) * y)) := by
    unfold stepSecond; ring
  rw [e1, e2, rot_normSq, Complex.normSq_mul, Complex.normSq_mul, h₁, h₂, one_mul, one_mul, rot_normSq', hcs]
  ring

theorem step_from_first (c s : ℝ) (z₁ z₂ : ℂ) :
    stepFirst c s z₁ z₂ 1 0 = (c : ℂ) ^ 2 * z₁ + (s : ℂ) ^ 2 * z₂ ∧
      stepSecond c s z₁ z₂ 1 0 = (c : ℂ) * (s : ℂ) * (z₁ - z₂) := by
  constructor <;> simp only [stepFirst, stepSecond] <;> ring

theorem splitter_from_first (θ : ℝ) :
    stepFirst (Real.cos θ) (Real.sin θ) 1 (-1) 1 0 = ((Real.cos (2 * θ) : ℝ) : ℂ) ∧
      stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) 1 0 = ((Real.sin (2 * θ) : ℝ) : ℂ) := by
  constructor
  · simp only [stepFirst]
    rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq θ]
    push_cast
    ring
  · simp only [stepSecond]
    rw [Real.sin_two_mul]
    push_cast
    ring

theorem turn_step (u x y : ℂ) :
    stepFirst 1 0 u 1 x y = u * x ∧ stepSecond 1 0 u 1 x y = y := by
  constructor <;> simp [stepFirst, stepSecond]

theorem two_record_probe_reached (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ θ : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧
      stepFirst 1 0 u 1 (stepFirst (Real.cos θ) (Real.sin θ) 1 (-1) 1 0)
          (stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) 1 0) = z ∧
      stepSecond 1 0 u 1 (stepFirst (Real.cos θ) (Real.sin θ) 1 (-1) 1 0)
          (stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) 1 0) = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hcos : Real.cos (Real.arccos ‖z‖) = ‖z‖ := Real.cos_arccos (by linarith) hz
  have hsin : Real.sin (Real.arccos ‖z‖) = Real.sqrt (1 - ‖z‖ ^ 2) := Real.sin_arccos ‖z‖
  refine ⟨Real.arccos ‖z‖ / 2, if z = 0 then 1 else z / (‖z‖ : ℂ), ?_, ?_, ?_⟩
  · by_cases h : z = 0
    · simp [h]
    · simp only [if_neg h]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0]
      exact div_self (norm_ne_zero_iff.mpr h)
  · obtain ⟨h1, h2⟩ := splitter_from_first (Real.arccos ‖z‖ / 2)
    rw [h1, h2, (turn_step _ _ _).1]
    rw [show 2 * (Real.arccos ‖z‖ / 2) = Real.arccos ‖z‖ by ring, hcos]
    by_cases h : z = 0
    · simp [h]
    · simp only [if_neg h]
      have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp
  · obtain ⟨h1, h2⟩ := splitter_from_first (Real.arccos ‖z‖ / 2)
    rw [h1, h2, (turn_step _ _ _).2]
    rw [show 2 * (Real.arccos ‖z‖ / 2) = Real.arccos ‖z‖ by ring, hsin]

theorem splitter_scaled (φ : ℝ) (a : ℂ) :
    stepFirst (Real.cos φ) (Real.sin φ) 1 (-1) a 0 = ((Real.cos (2 * φ) : ℝ) : ℂ) * a ∧
      stepSecond (Real.cos φ) (Real.sin φ) 1 (-1) a 0 = ((Real.sin (2 * φ) : ℝ) : ℂ) * a := by
  constructor
  · simp only [stepFirst]
    rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq φ]
    push_cast
    ring
  · simp only [stepSecond]
    rw [Real.sin_two_mul]
    push_cast
    ring

theorem three_record_probe_reached (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    ∃ θ φ : ℝ,
      stepFirst (Real.cos θ) (Real.sin θ) 1 (-1) 1 0 = ((Real.sqrt x : ℝ) : ℂ) ∧
      stepFirst (Real.cos φ) (Real.sin φ) 1 (-1) (stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) 1 0) 0 =
        ((Real.sqrt y : ℝ) : ℂ) ∧
      stepSecond (Real.cos φ) (Real.sin φ) 1 (-1) (stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) 1 0) 0 =
        ((Real.sqrt z : ℝ) : ℂ) := by
  have hx1 : x ≤ 1 := by linarith
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsx1 : Real.sqrt x ≤ 1 := by
    calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  have hc : Real.cos (Real.arccos (Real.sqrt x)) = Real.sqrt x := Real.cos_arccos (by linarith) hsx1
  have hsn : Real.sin (Real.arccos (Real.sqrt x)) = Real.sqrt (1 - x) := by
    rw [Real.sin_arccos, Real.sq_sqrt hx]
  have h2θ : 2 * (Real.arccos (Real.sqrt x) / 2) = Real.arccos (Real.sqrt x) := by ring
  by_cases hrest : 1 - x = 0
  · have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    refine ⟨Real.arccos (Real.sqrt x) / 2, 0, ?_, ?_, ?_⟩
    · rw [(splitter_from_first _).1, h2θ, hc]
    · rw [(splitter_from_first _).2, (splitter_scaled _ _).1, h2θ, hsn, hrest, hy0]
      simp
    · rw [(splitter_from_first _).2, (splitter_scaled _ _).2, h2θ, hsn, hrest, hz0]
      simp
  · have hpos : 0 < 1 - x := lt_of_le_of_ne (by linarith) (Ne.symm hrest)
    have hsr : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
    set w := Real.sqrt y / Real.sqrt (1 - x) with hw
    have hw0 : 0 ≤ w := div_nonneg (Real.sqrt_nonneg y) hsr.le
    have hw1 : w ≤ 1 := by
      rw [hw, div_le_one hsr]
      exact Real.sqrt_le_sqrt (by linarith)
    have hwsq : w ^ 2 = y / (1 - x) := by
      rw [hw, div_pow, Real.sq_sqrt hy, Real.sq_sqrt hpos.le]
    have hcw : Real.cos (Real.arccos w) = w := Real.cos_arccos (by linarith) hw1
    have hsw : Real.sin (Real.arccos w) = Real.sqrt (1 - w ^ 2) := Real.sin_arccos w
    have h2φ : 2 * (Real.arccos w / 2) = Real.arccos w := by ring
    refine ⟨Real.arccos (Real.sqrt x) / 2, Real.arccos w / 2, ?_, ?_, ?_⟩
    · rw [(splitter_from_first _).1, h2θ, hc]
    · rw [(splitter_from_first _).2, (splitter_scaled _ _).1, h2θ, hsn, h2φ, hcw, hw]
      have hne : ((Real.sqrt (1 - x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
    · rw [(splitter_from_first _).2, (splitter_scaled _ _).2, h2θ, hsn, h2φ, hsw, hwsq]
      have hfrac : 1 - y / (1 - x) = z / (1 - x) := by
        field_simp
        linarith
      rw [hfrac, Real.sqrt_div' z hpos.le]
      have hne : ((Real.sqrt (1 - x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]

noncomputable def balanced (x y : ℂ) : ℂ × ℂ :=
  ((x + y) / ((Real.sqrt 2 : ℝ) : ℂ), (x - y) / ((Real.sqrt 2 : ℝ) : ℂ))

theorem splitter_general (θ : ℝ) (x y : ℂ) :
    stepFirst (Real.cos θ) (Real.sin θ) 1 (-1) x y =
        ((Real.cos (2 * θ) : ℝ) : ℂ) * x + ((Real.sin (2 * θ) : ℝ) : ℂ) * y ∧
      stepSecond (Real.cos θ) (Real.sin θ) 1 (-1) x y =
        ((Real.sin (2 * θ) : ℝ) : ℂ) * x - ((Real.cos (2 * θ) : ℝ) : ℂ) * y := by
  have hpy := Real.cos_sq_add_sin_sq θ
  constructor
  · simp only [stepFirst]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have h : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    push_cast
    linear_combination (-x) * h
  · simp only [stepSecond]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have h : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
    push_cast
    linear_combination y * h

theorem balanced_is_the_splitter_step (x y : ℂ) :
    stepFirst (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8)) 1 (-1) x y = (balanced x y).1 ∧
      stepSecond (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8)) 1 (-1) x y = (balanced x y).2 := by
  obtain ⟨h1, h2⟩ := splitter_general (Real.pi / 8) x y
  have h4 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h4, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1 h2
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have hss : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [h1, balanced]
    field_simp
    push_cast
    linear_combination (x + y) * hss / 2
  · rw [h2, balanced]
    field_simp
    push_cast
    linear_combination (x - y) * hss / 2

theorem balanced_pair_from_first (u : ℂ) :
    balanced (u * (balanced 1 0).1) (balanced 1 0).2 = ((u + 1) / 2, (u - 1) / 2) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have hss : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast this
  simp only [balanced]
  ext
  · simp only
    field_simp
    linear_combination (-(u + 1)) * hss
  · simp only
    field_simp
    linear_combination (-(u - 1)) * hss

theorem balanced_pair_reaches (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      w * (balanced (u * (balanced 1 0).1) (balanced 1 0).2).1 = z ∧
      v * (balanced (u * (balanced 1 0).1) (balanced 1 0).2).2 = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
  set r : ℝ := ‖z‖ with hr
  set s : ℝ := Real.sqrt (1 - r ^ 2) with hsdef
  have hr0 : 0 ≤ r := norm_nonneg z
  have hs2 : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hrsC : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    have : r ^ 2 + s ^ 2 = 1 := by linarith
    exact_mod_cast this
  set p : ℂ := (r : ℂ) + Complex.I * (s : ℂ) with hp
  have hpp : (starRingEnd ℂ) p * p = 1 := by
    rw [hp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    linear_combination hrsC - (s : ℂ) ^ 2 * Complex.I_sq
  have hnp : ‖p‖ = 1 := by
    rw [Complex.conj_mul'] at hpp
    have h2 : (‖p‖ : ℂ) ^ 2 = 1 := hpp
    have h3 : ‖p‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg p]
  have hncp : ‖(starRingEnd ℂ) p‖ = 1 := by rw [Complex.norm_conj]; exact hnp
  refine ⟨p ^ 2, -Complex.I * (starRingEnd ℂ) p, if z = 0 then 1 else (z / (r : ℂ)) * (starRingEnd ℂ) p,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_pow, hnp, one_pow]
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hncp]
  · by_cases h0 : z = 0
    · simp [h0]
    · simp only [if_neg h0]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hncp, mul_one, hr]
      exact div_self (norm_ne_zero_iff.mpr h0)
  · rw [balanced_pair_from_first]
    simp only
    by_cases h0 : z = 0
    · have hr00 : r = 0 := by rw [hr, h0, norm_zero]
      have hs1 : s = 1 := by rw [hsdef, hr00]; norm_num
      simp only [h0]
      rw [hp, hr00, hs1]
      push_cast
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    · simp only [if_neg h0]
      have hrne : (r : ℂ) ≠ 0 := by
        have : r ≠ 0 := by rw [hr]; exact norm_ne_zero_iff.mpr h0
        exact_mod_cast this
      have hkey : (p ^ 2 + 1) / 2 = (r : ℂ) * p := by
        rw [hp]
        linear_combination ((s : ℂ) ^ 2 / 2) * Complex.I_sq - (1 / 2 : ℂ) * hrsC
      rw [hkey]
      rw [show z / (r : ℂ) * (starRingEnd ℂ) p * ((r : ℂ) * p) = z * ((starRingEnd ℂ) p * p) * ((r : ℂ) / (r : ℂ)) by ring,
        hpp, div_self hrne]
      ring
  · rw [balanced_pair_from_first]
    simp only
    have hkey : (p ^ 2 - 1) / 2 = Complex.I * (s : ℂ) * p := by
      rw [hp]
      linear_combination (1 / 2 : ℂ) * hrsC - ((s : ℂ) ^ 2 / 2) * Complex.I_sq
    rw [hkey]
    linear_combination (-(Complex.I ^ 2) * (s : ℂ)) * hpp - (s : ℂ) * Complex.I_sq

theorem balanced_pair_scaled (u a : ℂ) :
    balanced (u * (balanced a 0).1) (balanced a 0).2 = ((u + 1) / 2 * a, (u - 1) / 2 * a) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have hss : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast this
  simp only [balanced]
  ext
  · simp only
    field_simp
    linear_combination (-(u + 1) * a) * hss
  · simp only
    field_simp
    linear_combination (-(u - 1) * a) * hss

theorem balanced_pair_turns (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      w * ((u + 1) / 2) = z ∧ v * ((u - 1) / 2) = ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨u, v, w, hu, hv, hw, h1, h2⟩ := balanced_pair_reaches z hz
  rw [balanced_pair_from_first] at h1 h2
  exact ⟨u, v, w, hu, hv, hw, h1, h2⟩

theorem three_record_probe_by_balanced (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    ∃ u₁ v₁ w₁ u₂ v₂ w₂ : ℂ, ‖u₁‖ = 1 ∧ ‖v₁‖ = 1 ∧ ‖w₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖v₂‖ = 1 ∧ ‖w₂‖ = 1 ∧
      w₁ * ((u₁ + 1) / 2) = ((Real.sqrt x : ℝ) : ℂ) ∧
      w₂ * ((u₂ + 1) / 2 * (v₁ * ((u₁ - 1) / 2))) = ((Real.sqrt y : ℝ) : ℂ) ∧
      v₂ * ((u₂ - 1) / 2 * (v₁ * ((u₁ - 1) / 2))) = ((Real.sqrt z : ℝ) : ℂ) := by
  have hx1 : x ≤ 1 := by linarith
  have hnx : ‖((Real.sqrt x : ℝ) : ℂ)‖ = Real.sqrt x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
  have hsx1 : Real.sqrt x ≤ 1 := by
    calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  obtain ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, h1, h2⟩ := balanced_pair_turns ((Real.sqrt x : ℝ) : ℂ) (by rw [hnx]; exact hsx1)
  rw [hnx, Real.sq_sqrt hx] at h2
  by_cases hrest : 1 - x = 0
  · have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    have ha : v₁ * ((u₁ - 1) / 2) = 0 := by rw [h2, hrest]; simp
    refine ⟨u₁, v₁, w₁, 1, 1, 1, hu₁, hv₁, hw₁, by simp, by simp, by simp, h1, ?_, ?_⟩
    · rw [ha, hy0]; simp
    · rw [ha, hz0]; simp
  · have hpos : 0 < 1 - x := lt_of_le_of_ne (by linarith) (Ne.symm hrest)
    have hsr : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
    set q : ℝ := Real.sqrt y / Real.sqrt (1 - x) with hq
    have hq0 : 0 ≤ q := div_nonneg (Real.sqrt_nonneg y) hsr.le
    have hq1 : q ≤ 1 := by
      rw [hq, div_le_one hsr]
      exact Real.sqrt_le_sqrt (by linarith)
    have hnq : ‖((q : ℝ) : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    obtain ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, h3, h4⟩ := balanced_pair_turns ((q : ℝ) : ℂ) (by rw [hnq]; exact hq1)
    rw [hnq] at h4
    have hqsq : q ^ 2 = y / (1 - x) := by rw [hq, div_pow, Real.sq_sqrt hy, Real.sq_sqrt hpos.le]
    have hfrac : 1 - y / (1 - x) = z / (1 - x) := by
      field_simp
      linarith
    refine ⟨u₁, v₁, w₁, u₂, v₂, w₂, hu₁, hv₁, hw₁, hu₂, hv₂, hw₂, h1, ?_, ?_⟩
    · rw [h2, show w₂ * ((u₂ + 1) / 2 * ((Real.sqrt (1 - x) : ℝ) : ℂ)) =
          (w₂ * ((u₂ + 1) / 2)) * ((Real.sqrt (1 - x) : ℝ) : ℂ) by ring, h3, hq]
      have hne : ((Real.sqrt (1 - x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
    · rw [h2, show v₂ * ((u₂ - 1) / 2 * ((Real.sqrt (1 - x) : ℝ) : ℂ)) =
          (v₂ * ((u₂ - 1) / 2)) * ((Real.sqrt (1 - x) : ℝ) : ℂ) by ring, h4, hqsq, hfrac,
        Real.sqrt_div' z hpos.le]
      have hne : ((Real.sqrt (1 - x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
      push_cast
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]

end RecognitionPhysics.Derivation.Quantum.OpenPosting
