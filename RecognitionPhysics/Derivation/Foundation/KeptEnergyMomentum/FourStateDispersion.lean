import Mathlib

/-!
# The long wavelength limit

The limit is taken from positive scales. The stated formula concerns
the square of a rescaled rate, including the specified mass term.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

def cosProd (k : Fin 3 → ℝ) : ℝ := Real.cos (k 0 / 2) * Real.cos (k 1 / 2) * Real.cos (k 2 / 2)

def cosSum (k : Fin 3 → ℝ) : ℝ := Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2)

def A0 (k : Fin 3 → ℝ) : ℝ := Real.sin (k 0 / 2) * (Real.cos (k 1 / 2) * Real.cos (k 2 / 2))
def A1 (k : Fin 3 → ℝ) : ℝ := Real.sin (k 1 / 2) * (Real.cos (k 0 / 2) * Real.cos (k 2 / 2))
def A2 (k : Fin 3 → ℝ) : ℝ := Real.sin (k 2 / 2) * (Real.cos (k 0 / 2) * Real.cos (k 1 / 2))

def dispersion (m : ℝ) (k : Fin 3 → ℝ) (w : ℝ) : ℝ :=
  (m + 2 * (1 - w ^ 2) + 4 * (1 - cosProd k * w) + (3 - cosSum k)) ^ 2 - 4 * (w ^ 2 - 1) * (w + 2 * cosProd k) ^ 2 +
    ((4 * A0 k * w + Real.sin (k 0)) ^ 2 + (4 * A1 k * w + Real.sin (k 1)) ^ 2 + (4 * A2 k * w + Real.sin (k 2)) ^ 2)

def qa (m : ℝ) (k : Fin 3 → ℝ) : ℝ := 4 - 4 * (m + 6 + (3 - cosSum k)) + 16 * (A0 k ^ 2 + A1 k ^ 2 + A2 k ^ 2)

def qb (m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  16 * cosProd k - 8 * (m + 6 + (3 - cosSum k)) * cosProd k + 8 * (A0 k * Real.sin (k 0) + A1 k * Real.sin (k 1) + A2 k * Real.sin (k 2))

def qc (m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (m + 6 + (3 - cosSum k)) ^ 2 + 16 * cosProd k ^ 2 + (Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2)

theorem disp_eq (m : ℝ) (k : Fin 3 → ℝ) (w : ℝ) : dispersion m k w = qa m k * w ^ 2 + qb m k * w + qc m k := by
  unfold dispersion qa qb qc
  ring

theorem disp_nonneg_unit (m : ℝ) (k : Fin 3 → ℝ) (w : ℝ) (hw : w ^ 2 ≤ 1) : 0 ≤ dispersion m k w := by
  unfold dispersion
  have h1 : 0 ≤ (1 - w ^ 2) * (w + 2 * cosProd k) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [sq_nonneg (m + 2 * (1 - w ^ 2) + 4 * (1 - cosProd k * w) + (3 - cosSum k)),
    sq_nonneg (4 * A0 k * w + Real.sin (k 0)), sq_nonneg (4 * A1 k * w + Real.sin (k 1)),
    sq_nonneg (4 * A2 k * w + Real.sin (k 2))]

theorem poly_bound (u0 u1 u2 : ℝ) (h0 : 0 ≤ u0) (h0' : u0 ≤ 1) (h1 : 0 ≤ u1) (h1' : u1 ≤ 1) (h2 : 0 ≤ u2)
    (h2' : u2 ≤ 1) :
    (2 * u0 - 1) + (2 * u1 - 1) + (2 * u2 - 1) +
        4 * ((1 - u0) * u1 * u2 + (1 - u1) * u0 * u2 + (1 - u2) * u0 * u1) ≤ 5 := by
  have a0 : 0 ≤ 1 - u0 := by linarith
  have a1 : 0 ≤ 1 - u1 := by linarith
  have a2 : 0 ≤ 1 - u2 := by linarith
  nlinarith [mul_nonneg (mul_nonneg a0 a1) a2, mul_nonneg (mul_nonneg h0 a1) a2, mul_nonneg (mul_nonneg a0 h1) a2,
    mul_nonneg (mul_nonneg a0 a1) h2, mul_nonneg (mul_nonneg h0 h1) h2]

theorem C_A_bound (k : Fin 3 → ℝ) : cosSum k + 4 * (A0 k ^ 2 + A1 k ^ 2 + A2 k ^ 2) ≤ 5 := by
  have e : ∀ x : ℝ, Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := fun x => by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  have hs : ∀ x : ℝ, Real.sin (x / 2) ^ 2 = 1 - Real.cos (x / 2) ^ 2 := fun x => by
    have := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hA0 : A0 k ^ 2 = (1 - Real.cos (k 0 / 2) ^ 2) * Real.cos (k 1 / 2) ^ 2 * Real.cos (k 2 / 2) ^ 2 := by
    unfold A0
    rw [mul_pow, mul_pow, hs]
    ring
  have hA1 : A1 k ^ 2 = (1 - Real.cos (k 1 / 2) ^ 2) * Real.cos (k 0 / 2) ^ 2 * Real.cos (k 2 / 2) ^ 2 := by
    unfold A1
    rw [mul_pow, mul_pow, hs]
    ring
  have hA2 : A2 k ^ 2 = (1 - Real.cos (k 2 / 2) ^ 2) * Real.cos (k 0 / 2) ^ 2 * Real.cos (k 1 / 2) ^ 2 := by
    unfold A2
    rw [mul_pow, mul_pow, hs]
    ring
  have hC : cosSum k = (2 * Real.cos (k 0 / 2) ^ 2 - 1) + (2 * Real.cos (k 1 / 2) ^ 2 - 1) +
      (2 * Real.cos (k 2 / 2) ^ 2 - 1) := by
    unfold cosSum
    rw [e (k 0), e (k 1), e (k 2)]
  rw [hC, hA0, hA1, hA2]
  exact poly_bound _ _ _ (sq_nonneg _) (Real.cos_sq_le_one _) (sq_nonneg _) (Real.cos_sq_le_one _) (sq_nonneg _)
    (Real.cos_sq_le_one _)

theorem qa_le (m : ℝ) (k : Fin 3 → ℝ) : qa m k ≤ -(12 + 4 * m) := by
  have := C_A_bound k
  unfold qa
  linarith

theorem qa_neg (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) : qa m k < 0 := by
  have := qa_le m k
  linarith

def lowerRoot (m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (-(qb m k) + Real.sqrt (qb m k ^ 2 - 4 * qa m k * qc m k)) / (2 * qa m k)

def upperRoot (m : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (-(qb m k) - Real.sqrt (qb m k ^ 2 - 4 * qa m k * qc m k)) / (2 * qa m k)

theorem factors_explicit (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) :
    lowerRoot m k ≤ -1 ∧ 1 ≤ upperRoot m k ∧
      ∀ w : ℝ, dispersion m k w = qa m k * (w - lowerRoot m k) * (w - upperRoot m k) := by
  unfold lowerRoot upperRoot
  have ha : qa m k < 0 := qa_neg m hm k
  have ha0 : qa m k ≠ 0 := ha.ne
  have h0 := disp_nonneg_unit m k 0 (by norm_num)
  have hp1 := disp_nonneg_unit m k 1 (by norm_num)
  have hm1 := disp_nonneg_unit m k (-1) (by norm_num)
  rw [disp_eq] at h0 hp1 hm1
  set a := qa m k with hadef
  set b := qb m k with hbdef
  set c := qc m k with hcdef
  have hc0 : 0 ≤ c := by simpa using h0
  have hD : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b]
  set s := Real.sqrt (b ^ 2 - 4 * a * c) with hsdef
  have hss : s * s = b ^ 2 - 4 * a * c := Real.mul_self_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set r₁ := (-b + s) / (2 * a) with hr1
  set r₂ := (-b - s) / (2 * a) with hr2
  have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha0
  have e1 : 2 * a * r₁ = -b + s := by rw [hr1]; field_simp
  have e2 : 2 * a * r₂ = -b - s := by rw [hr2]; field_simp
  have hfac : ∀ w : ℝ, a * w ^ 2 + b * w + c = a * (w - r₁) * (w - r₂) := by
    intro w
    have key : 4 * a * (a * (w - r₁) * (w - r₂)) = 4 * a * (a * w ^ 2 + b * w + c) := by
      have : 4 * a * (a * (w - r₁) * (w - r₂)) = (2 * a * w - 2 * a * r₁) * (2 * a * w - 2 * a * r₂) := by ring
      rw [this, e1, e2]
      linear_combination (-1 : ℝ) * hss
    exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0) key).symm
  have hle : r₁ ≤ r₂ := by nlinarith
  rw [hfac] at hp1 hm1
  have hX1 : (1 - r₁) * (1 - r₂) ≤ 0 := by nlinarith
  have hXm : (-1 - r₁) * (-1 - r₂) ≤ 0 := by nlinarith
  refine ⟨?_, ?_, fun w => by rw [disp_eq]; exact hfac w⟩
  · by_contra h
    push_neg at h
    nlinarith
  · by_contra h
    push_neg at h
    nlinarith

theorem factors_iff (m : ℝ) :
    (∀ k : Fin 3 → ℝ, ∃ r₁ r₂ : ℝ, r₁ ≤ -1 ∧ 1 ≤ r₂ ∧ ∀ w : ℝ, dispersion m k w = qa m k * (w - r₁) * (w - r₂)) ↔
      -3 < m := by
  constructor
  · intro h
    obtain ⟨r₁, r₂, h1, _, hf⟩ := h ![0, 0, Real.pi]
    have hv := hf r₁
    rw [disp_eq, sub_self, mul_zero, zero_mul] at hv
    have ea : qa m ![0, 0, Real.pi] = -12 - 4 * m := by
      simp [qa, cosSum, A0, A1, A2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have eb : qb m ![0, 0, Real.pi] = 0 := by
      simp [qb, cosProd, A0, A1, A2, Real.cos_pi_div_two]
    have ec : qc m ![0, 0, Real.pi] = (m + 8) ^ 2 := by
      simp [qc, cosSum, cosProd, Real.cos_pi_div_two]
      ring
    rw [ea, eb, ec] at hv
    by_contra hm
    push_neg at hm
    have hr : 1 ≤ r₁ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (m + 8)]
  · intro hm k
    obtain ⟨h1, h2, hf⟩ := factors_explicit m hm k
    exact ⟨_, _, h1, h2, hf⟩

def rate (r : ℝ) : ℝ := Real.log (|r| + Real.sqrt (r ^ 2 - 1))

theorem rate_spec (r : ℝ) (hr : 1 ≤ |r|) :
    0 ≤ rate r ∧ Real.cosh (rate r) = |r| ∧ 0 < Real.exp (-(2 * rate r)) ∧ Real.exp (-(2 * rate r)) ≤ 1 := by
  have hq : 0 ≤ r ^ 2 - 1 := by nlinarith [sq_abs r, abs_nonneg r]
  set q := Real.sqrt (r ^ 2 - 1) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = r ^ 2 - 1 := Real.mul_self_sqrt hq
  have hy1 : 1 ≤ |r| + q := by linarith
  have hy0 : 0 < |r| + q := by linarith
  have hinv : (|r| + q)⁻¹ = |r| - q := by
    have hprod : (|r| + q) * (|r| - q) = 1 := by nlinarith [sq_abs r]
    rw [inv_eq_of_mul_eq_one_right hprod]
  have hE : 0 ≤ rate r := Real.log_nonneg hy1
  refine ⟨hE, ?_, Real.exp_pos _, ?_⟩
  · unfold rate
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hy0, hinv]
    ring
  · rw [Real.exp_le_one_iff]
    linarith

def waveRate (m : ℝ) (k : Fin 3 → ℝ) : ℝ := rate (upperRoot m k)

def waveFactor (m : ℝ) (k : Fin 3 → ℝ) : ℝ := Real.exp (-(2 * waveRate m k))

theorem waveFactor_mem (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) : 0 < waveFactor m k ∧ waveFactor m k ≤ 1 := by
  obtain ⟨-, hu, -⟩ := factors_explicit m hm k
  obtain ⟨-, -, h1, h2⟩ := rate_spec (upperRoot m k) (by rw [abs_of_pos (by linarith)]; exact hu)
  exact ⟨h1, h2⟩

theorem cos_bounds (x : ℝ) : -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 := ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

theorem sin_bounds (x : ℝ) : -1 ≤ Real.sin x ∧ Real.sin x ≤ 1 := ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩

theorem unit_mul {x y : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) : -1 ≤ x * y ∧ x * y ≤ 1 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hy2),
    mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy2), mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hy1)]

theorem P_bounds (k : Fin 3 → ℝ) : -1 ≤ cosProd k ∧ cosProd k ≤ 1 :=
  unit_mul (unit_mul (cos_bounds _) (cos_bounds _)) (cos_bounds _)

theorem C_bounds (k : Fin 3 → ℝ) : -3 ≤ cosSum k ∧ cosSum k ≤ 3 := by
  have h0 := cos_bounds (k 0)
  have h1 := cos_bounds (k 1)
  have h2 := cos_bounds (k 2)
  unfold cosSum
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem qb_bound (m : ℝ) (k : Fin 3 → ℝ) : |qb m k| ≤ 40 + 8 * (|m| + 12) := by
  have hP := P_bounds k
  have hC := C_bounds k
  have hA0 : -1 ≤ A0 k * Real.sin (k 0) ∧ A0 k * Real.sin (k 0) ≤ 1 :=
    unit_mul (unit_mul (sin_bounds _) (unit_mul (cos_bounds _) (cos_bounds _))) (sin_bounds _)
  have hA1 : -1 ≤ A1 k * Real.sin (k 1) ∧ A1 k * Real.sin (k 1) ≤ 1 :=
    unit_mul (unit_mul (sin_bounds _) (unit_mul (cos_bounds _) (cos_bounds _))) (sin_bounds _)
  have hA2 : -1 ≤ A2 k * Real.sin (k 2) ∧ A2 k * Real.sin (k 2) ≤ 1 :=
    unit_mul (unit_mul (sin_bounds _) (unit_mul (cos_bounds _) (cos_bounds _))) (sin_bounds _)
  have hm1 := le_abs_self m
  have hm2 := neg_abs_le m
  have hp1 : (0 : ℝ) ≤ 1 + cosProd k := by linarith [hP.1]
  have hp2 : (0 : ℝ) ≤ 1 - cosProd k := by linarith [hP.2]
  have hx1 : (0 : ℝ) ≤ |m| + 12 - (m + 6 + (3 - cosSum k)) := by linarith [hC.1, hC.2]
  have hx2 : (0 : ℝ) ≤ |m| + 12 + (m + 6 + (3 - cosSum k)) := by linarith [hC.1, hC.2]
  have hXP1 : (m + 6 + (3 - cosSum k)) * cosProd k ≤ |m| + 12 := by
    nlinarith [mul_nonneg hx1 hp1, mul_nonneg hx2 hp2]
  have hXP2 : -(|m| + 12) ≤ (m + 6 + (3 - cosSum k)) * cosProd k := by
    nlinarith [mul_nonneg hx1 hp2, mul_nonneg hx2 hp1]
  unfold qb
  rw [abs_le]
  constructor <;> nlinarith [hP.1, hP.2, hA0.1, hA0.2, hA1.1, hA1.2, hA2.1, hA2.2]

theorem qc_bound (m : ℝ) (k : Fin 3 → ℝ) : qc m k ≤ (|m| + 12) ^ 2 + 19 := by
  have hP := P_bounds k
  have hC := C_bounds k
  have h0 := sin_bounds (k 0)
  have h1 := sin_bounds (k 1)
  have h2 := sin_bounds (k 2)
  have hm1 := le_abs_self m
  have hm2 := neg_abs_le m
  have hx1 : (0 : ℝ) ≤ |m| + 12 - (m + 6 + (3 - cosSum k)) := by linarith [hC.1, hC.2]
  have hx2 : (0 : ℝ) ≤ |m| + 12 + (m + 6 + (3 - cosSum k)) := by linarith [hC.1, hC.2]
  unfold qc
  nlinarith [mul_nonneg hx1 hx2, mul_nonneg (by linarith [hP.2] : (0 : ℝ) ≤ 1 - cosProd k) (by linarith [hP.1] : (0 : ℝ) ≤ 1 + cosProd k),
    mul_nonneg (by linarith [h0.2] : (0 : ℝ) ≤ 1 - Real.sin (k 0)) (by linarith [h0.1] : (0 : ℝ) ≤ 1 + Real.sin (k 0)),
    mul_nonneg (by linarith [h1.2] : (0 : ℝ) ≤ 1 - Real.sin (k 1)) (by linarith [h1.1] : (0 : ℝ) ≤ 1 + Real.sin (k 1)),
    mul_nonneg (by linarith [h2.2] : (0 : ℝ) ≤ 1 - Real.sin (k 2)) (by linarith [h2.1] : (0 : ℝ) ≤ 1 + Real.sin (k 2))]

theorem root_bound (a b c r α B K : ℝ) (hα : 0 < α) (ha : a ≤ -α) (hb : |b| ≤ B) (hc : c ≤ K) (hK : 0 ≤ K)
    (hr : 1 ≤ |r|) (h : a * r ^ 2 + b * r + c = 0) : |r| ≤ (B + K) / α := by
  rw [le_div_iff₀ hα]
  have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  have hbr : b * r ≤ |b| * |r| := by rw [← abs_mul]; exact le_abs_self _
  have hbB : |b| * |r| ≤ B * |r| := mul_le_mul_of_nonneg_right hb (abs_nonneg r)
  have hKr : K ≤ K * |r| := by nlinarith
  have har : α * r ^ 2 ≤ -a * r ^ 2 := by nlinarith [sq_nonneg r]
  have h1 : α * |r| ^ 2 ≤ B * |r| + K * |r| := by rw [← hr2]; linarith
  have hr0 : 0 < |r| := by linarith
  nlinarith

theorem exp_neg_two_log (y : ℝ) (hy : 0 < y) : Real.exp (-(2 * Real.log y)) = (y ^ 2)⁻¹ := by
  rw [show -(2 * Real.log y) = Real.log ((y ^ 2)⁻¹) by rw [Real.log_inv, Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

theorem factor_floor (r K : ℝ) (hr : 1 ≤ |r|) (hK : |r| ≤ K) : 1 / (4 * K ^ 2) ≤ Real.exp (-(2 * rate r)) := by
  have hq : 0 ≤ r ^ 2 - 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hq0 : 0 ≤ Real.sqrt (r ^ 2 - 1) := Real.sqrt_nonneg _
  have hqr : Real.sqrt (r ^ 2 - 1) ≤ |r| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy0 : 0 < |r| + Real.sqrt (r ^ 2 - 1) := by linarith
  unfold rate
  rw [exp_neg_two_log _ hy0, one_div]
  apply inv_anti₀ (by positivity)
  nlinarith

theorem uniform_floor (m : ℝ) (hm : -3 < m) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (k : Fin 3 → ℝ) (r : ℝ), dispersion m k r = 0 →
      1 ≤ |r| ∧ μ₀ ≤ Real.exp (-(2 * rate r)) ∧ Real.exp (-(2 * rate r)) ≤ 1 := by
  have hα : 0 < 12 + 4 * m := by linarith
  refine ⟨1 / (4 * ((40 + 8 * (|m| + 12) + ((|m| + 12) ^ 2 + 19)) / (12 + 4 * m)) ^ 2), ?_, fun k r hr => ?_⟩
  · have : 0 < 40 + 8 * (|m| + 12) + ((|m| + 12) ^ 2 + 19) := by positivity
    positivity
  obtain ⟨h1, h2, hf⟩ := factors_explicit m hm k
  have habs : 1 ≤ |r| := by
    have hr' := hr
    rw [hf] at hr'
    rcases mul_eq_zero.1 hr' with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (qa_neg m hm k).ne
      · have e : r = lowerRoot m k := by linarith
        rw [e, abs_of_neg (by linarith)]
        linarith
    · have e : r = upperRoot m k := by linarith
      rw [e, abs_of_pos (by linarith)]
      exact h2
  have hpoly : qa m k * r ^ 2 + qb m k * r + qc m k = 0 := by rw [← disp_eq]; exact hr
  have hbound := root_bound (qa m k) (qb m k) (qc m k) r (12 + 4 * m) (40 + 8 * (|m| + 12)) ((|m| + 12) ^ 2 + 19) hα
    (qa_le m k) (qb_bound m k) (qc_bound m k) (by positivity) habs hpoly
  obtain ⟨_, _, _, hle⟩ := rate_spec r habs
  exact ⟨habs, factor_floor r _ habs hbound, hle⟩

theorem qa_k0 (m : ℝ) : qa m 0 = -20 - 4 * m := by
  simp [qa, cosSum, A0, A1, A2]
  ring

theorem qb_k0 (m : ℝ) : qb m 0 = -32 - 8 * m := by
  simp [qb, cosSum, cosProd, A0, A1, A2]
  ring

theorem qc_k0 (m : ℝ) : qc m 0 = (m + 6) ^ 2 + 16 := by
  simp [qc, cosSum, cosProd]
  ring

theorem upper_k0_zero : upperRoot 0 0 = 1 := by
  obtain ⟨hl, -, hf⟩ := factors_explicit 0 (by norm_num) 0
  have h1 := hf 1
  rw [disp_eq, qa_k0, qb_k0, qc_k0] at h1
  have hq : (-20 - 4 * (0 : ℝ)) ≠ 0 := by norm_num
  have h2 : (-20 - 4 * (0 : ℝ)) * ((1 - lowerRoot 0 0) * (1 - upperRoot 0 0)) = 0 := by
    rw [← mul_assoc, ← h1]
    norm_num
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h hq
  · rcases mul_eq_zero.1 h with h' | h'
    · exfalso
      linarith
    · linarith

theorem upper_k0_ge (W : ℝ) (hW : 1 ≤ W) : W ≤ upperRoot (4 * W ^ 2 + 8 * W + 20) 0 := by
  have hm : (-3 : ℝ) < 4 * W ^ 2 + 8 * W + 20 := by nlinarith
  obtain ⟨hl, -, hf⟩ := factors_explicit _ hm 0
  have ha := qa_neg _ hm 0
  have hF : 0 ≤ dispersion (4 * W ^ 2 + 8 * W + 20) 0 W := by
    rw [disp_eq, qa_k0, qb_k0, qc_k0]
    nlinarith [sq_nonneg W]
  rw [hf] at hF
  by_contra h
  push_neg at h
  have h1 : 0 < W - lowerRoot (4 * W ^ 2 + 8 * W + 20) 0 := by linarith
  have h2 : 0 < W - upperRoot (4 * W ^ 2 + 8 * W + 20) 0 := by linarith
  have := mul_pos (mul_pos (neg_pos.2 ha) h1) h2
  nlinarith

theorem upper_k0_cont (B : ℝ) : ContinuousOn (fun m => upperRoot m 0) (Set.Icc 0 B) := by
  have hqa : Continuous (fun m : ℝ => qa m 0) := by
    simp only [qa_k0]
    fun_prop
  have hqb : Continuous (fun m : ℝ => qb m 0) := by
    simp only [qb_k0]
    fun_prop
  have hqc : Continuous (fun m : ℝ => qc m 0) := by
    simp only [qc_k0]
    fun_prop
  have hnum : Continuous (fun m : ℝ => -(qb m 0) - Real.sqrt (qb m 0 ^ 2 - 4 * qa m 0 * qc m 0)) := by fun_prop
  have hden : Continuous (fun m : ℝ => 2 * qa m 0) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn (fun m hm => ?_)
  have := qa_neg m (by linarith [hm.1]) 0
  exact mul_ne_zero two_ne_zero this.ne

theorem rate_cosh (E : ℝ) (hE : 0 ≤ E) : rate (Real.cosh E) = E := by
  have hc1 : 1 ≤ Real.cosh E := Real.one_le_cosh E
  obtain ⟨hR0, hcosh, -, -⟩ := rate_spec (Real.cosh E) (by rw [abs_of_pos (by linarith)]; exact hc1)
  rw [abs_of_pos (by linarith)] at hcosh
  have habs : |rate (Real.cosh E)| = |E| := by
    apply le_antisymm
    · exact Real.cosh_le_cosh.1 hcosh.le
    · exact Real.cosh_le_cosh.1 hcosh.ge
  rwa [abs_of_nonneg hR0, abs_of_nonneg hE] at habs

theorem factors_fill (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : ∃ m : ℝ, 0 ≤ m ∧ waveFactor m 0 = x := by
  set E := -Real.log x / 2 with hEdef
  have hE : 0 ≤ E := by
    have := Real.log_nonpos hx0.le hx1
    rw [hEdef]
    linarith
  set W := Real.cosh E with hWdef
  have hW : 1 ≤ W := Real.one_le_cosh E
  set B := 4 * W ^ 2 + 8 * W + 20 with hBdef
  have hB : 0 ≤ B := by positivity
  have hmem : W ∈ Set.Icc (upperRoot 0 0) (upperRoot B 0) :=
    ⟨by rw [upper_k0_zero]; exact hW, upper_k0_ge W hW⟩
  obtain ⟨m, hm, hmW⟩ := intermediate_value_Icc hB (upper_k0_cont B) hmem
  refine ⟨m, hm.1, ?_⟩
  unfold waveFactor waveRate
  rw [show upperRoot m 0 = W from hmW, hWdef, rate_cosh E hE, hEdef]
  rw [show -(2 * (-Real.log x / 2)) = Real.log x by ring, Real.exp_log hx0]

def kt (d : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := fun j => t * d j

def gg (d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  4 * (1 - Real.cos (t * d 0 / 2) * Real.cos (t * d 1 / 2) * Real.cos (t * d 2 / 2)) +
    (3 - (Real.cos (t * d 0) + Real.cos (t * d 1) + Real.cos (t * d 2)))

def h0 (d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  4 * (Real.sin (t * d 0 / 2) * (Real.cos (t * d 1 / 2) * Real.cos (t * d 2 / 2))) + Real.sin (t * d 0)

def h1 (d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  4 * (Real.sin (t * d 1 / 2) * (Real.cos (t * d 0 / 2) * Real.cos (t * d 2 / 2))) + Real.sin (t * d 1)

def h2 (d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  4 * (Real.sin (t * d 2 / 2) * (Real.cos (t * d 0 / 2) * Real.cos (t * d 1 / 2))) + Real.sin (t * d 2)

theorem disp_one_m (d : Fin 3 → ℝ) (μ t : ℝ) :
    dispersion (t * μ) (kt d t) 1 = (t * μ + gg d t) ^ 2 + (h0 d t ^ 2 + h1 d t ^ 2 + h2 d t ^ 2) := by
  simp only [dispersion, gg, h0, h1, h2, kt, cosProd, cosSum, A0, A1, A2]
  ring

theorem hd_sin (a : ℝ) : HasDerivAt (fun t => Real.sin (t * a)) a 0 := by
  have := (Real.hasDerivAt_sin (0 * a)).comp 0 (hasDerivAt_mul_const a)
  simpa using this

theorem hd_cos (a : ℝ) : HasDerivAt (fun t => Real.cos (t * a)) 0 0 := by
  have := (Real.hasDerivAt_cos (0 * a)).comp 0 (hasDerivAt_mul_const a)
  simpa using this

theorem hd_sin2 (a : ℝ) : HasDerivAt (fun t => Real.sin (t * a / 2)) (a / 2) 0 := by
  have := (Real.hasDerivAt_sin (0 * a / 2)).comp 0 ((hasDerivAt_mul_const a).div_const 2)
  simpa using this

theorem hd_cos2 (a : ℝ) : HasDerivAt (fun t => Real.cos (t * a / 2)) 0 0 := by
  have := (Real.hasDerivAt_cos (0 * a / 2)).comp 0 ((hasDerivAt_mul_const a).div_const 2)
  simpa using this

theorem hd_gg (d : Fin 3 → ℝ) : HasDerivAt (gg d) 0 0 := by
  have hP := ((hd_cos2 (d 0)).mul (hd_cos2 (d 1))).mul (hd_cos2 (d 2))
  have hC := ((hd_cos (d 0)).add (hd_cos (d 1))).add (hd_cos (d 2))
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hP).const_mul 4).add ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub hC)
  exact h.congr_deriv (by simp)

theorem hd_mg (d : Fin 3 → ℝ) (μ : ℝ) : HasDerivAt (fun t => t * μ + gg d t) μ 0 := by
  have h := (hasDerivAt_mul_const μ).add (hd_gg d)
  exact h.congr_deriv (by ring)

theorem hd_h0 (d : Fin 3 → ℝ) : HasDerivAt (h0 d) (3 * d 0) 0 := by
  have h := (((hd_sin2 (d 0)).mul ((hd_cos2 (d 1)).mul (hd_cos2 (d 2)))).const_mul 4).add (hd_sin (d 0))
  exact h.congr_deriv (by simp; ring)

theorem hd_h1 (d : Fin 3 → ℝ) : HasDerivAt (h1 d) (3 * d 1) 0 := by
  have h := (((hd_sin2 (d 1)).mul ((hd_cos2 (d 0)).mul (hd_cos2 (d 2)))).const_mul 4).add (hd_sin (d 1))
  exact h.congr_deriv (by simp; ring)

theorem hd_h2 (d : Fin 3 → ℝ) : HasDerivAt (h2 d) (3 * d 2) 0 := by
  have h := (((hd_sin2 (d 2)).mul ((hd_cos2 (d 0)).mul (hd_cos2 (d 1)))).const_mul 4).add (hd_sin (d 2))
  exact h.congr_deriv (by simp; ring)

theorem slope_lim {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) (h0 : f 0 = 0) :
    Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 f') := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t ht => Set.mem_compl_singleton_iff.2 (ne_of_gt (Set.mem_Ioi.1 ht))))
  refine hs.congr' (Eventually.of_forall (fun t => ?_))
  simp [h0, div_eq_inv_mul]

theorem disp_one_lim_m (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (fun t => dispersion (t * μ) (kt d t) 1 / t ^ 2) (𝓝[>] 0)
      (𝓝 (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2))) := by
  have L := ((slope_lim (hd_mg d μ) (by simp [gg]; norm_num)).pow 2).add
    ((((slope_lim (hd_h0 d) (by simp [h0])).pow 2).add ((slope_lim (hd_h1 d) (by simp [h1])).pow 2)).add
      ((slope_lim (hd_h2 d) (by simp [h2])).pow 2))
  have hv : μ ^ 2 + ((3 * d 0) ^ 2 + (3 * d 1) ^ 2 + (3 * d 2) ^ 2) = μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
    ring
  rw [hv] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  rw [disp_one_m]
  field_simp

theorem qa_lim_m (d : Fin 3 → ℝ) (μ : ℝ) : Tendsto (fun t => qa (t * μ) (kt d t)) (𝓝 0) (𝓝 (-20)) := by
  have hc : Continuous (fun t => qa (t * μ) (kt d t)) := by
    simp only [qa, cosSum, A0, A1, A2, kt]
    fun_prop
  have h := hc.tendsto 0
  have hv : qa (0 * μ) (kt d 0) = -20 := by
    simp [qa, cosSum, A0, A1, A2, kt]
    norm_num
  rwa [hv] at h

theorem qb_lim_m (d : Fin 3 → ℝ) (μ : ℝ) : Tendsto (fun t => qb (t * μ) (kt d t)) (𝓝 0) (𝓝 (-32)) := by
  have hc : Continuous (fun t => qb (t * μ) (kt d t)) := by
    simp only [qb, cosSum, cosProd, A0, A1, A2, kt]
    fun_prop
  have h := hc.tendsto 0
  have hv : qb (0 * μ) (kt d 0) = -32 := by
    simp [qb, cosSum, cosProd, A0, A1, A2, kt]
    norm_num
  rwa [hv] at h

theorem qc_lim_m (d : Fin 3 → ℝ) (μ : ℝ) : Tendsto (fun t => qc (t * μ) (kt d t)) (𝓝 0) (𝓝 52) := by
  have hc : Continuous (fun t => qc (t * μ) (kt d t)) := by
    simp only [qc, cosSum, cosProd, kt]
    fun_prop
  have h := hc.tendsto 0
  have hv : qc (0 * μ) (kt d 0) = 52 := by
    simp [qc, cosSum, cosProd, kt]
    norm_num
  rwa [hv] at h

theorem lower_lim_m (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (fun t => lowerRoot (t * μ) (kt d t)) (𝓝 0) (𝓝 (-13 / 5)) := by
  have h := ((qb_lim_m d μ).neg.add (((qb_lim_m d μ).pow 2).sub (((qa_lim_m d μ).const_mul 4).mul (qc_lim_m d μ))).sqrt).div
    ((qa_lim_m d μ).const_mul 2) (by norm_num)
  have hv : (-(-32 : ℝ) + Real.sqrt ((-32 : ℝ) ^ 2 - 4 * (-20) * 52)) / (2 * (-20)) = -13 / 5 := by
    rw [show (-32 : ℝ) ^ 2 - 4 * (-20) * 52 = (72 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hv] at h
  exact h

theorem mass_ev (μ : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), -3 < t * μ := by
  have h : Tendsto (fun t : ℝ => t * μ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const : Continuous fun t : ℝ => t * μ).tendsto 0)
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (h.eventually (Ioi_mem_nhds (by norm_num : (-3 : ℝ) < 0)))

def Qm (d : Fin 3 → ℝ) (μ t : ℝ) : ℝ := (upperRoot (t * μ) (kt d t) - 1) / t ^ 2

theorem Qm_lim (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (Qm d μ) (𝓝[>] 0) (𝓝 ((μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 72)) := by
  have hden : Tendsto (fun t => -(qa (t * μ) (kt d t)) * (1 - lowerRoot (t * μ) (kt d t))) (𝓝[>] 0) (𝓝 72) := by
    have h0 : Tendsto (fun t => -(qa (t * μ) (kt d t)) * (1 - lowerRoot (t * μ) (kt d t))) (𝓝 0)
        (𝓝 (-(-20 : ℝ) * (1 - (-13 / 5)))) :=
      (qa_lim_m d μ).neg.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (lower_lim_m d μ))
    have h := h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hv : -(-20 : ℝ) * (1 - (-13 / 5)) = 72 := by norm_num
    rw [hv] at h
    exact h
  have h := (disp_one_lim_m d μ).div hden (by norm_num)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mass_ev μ] with t ht hm
  have ht0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  obtain ⟨hl, -, hf⟩ := factors_explicit (t * μ) hm (kt d t)
  have ha := qa_neg (t * μ) hm (kt d t)
  have hden0 : -(qa (t * μ) (kt d t)) * (1 - lowerRoot (t * μ) (kt d t)) ≠ 0 := by
    have : 0 < -(qa (t * μ) (kt d t)) * (1 - lowerRoot (t * μ) (kt d t)) := mul_pos (by linarith) (by linarith)
    exact this.ne'
  have h1 := hf 1
  unfold Qm
  simp only [Pi.div_apply]
  rw [h1, div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht0) hden0) (pow_ne_zero 2 ht0)]
  ring

theorem upper_lim_m (d : Fin 3 → ℝ) (μ : ℝ) : Tendsto (fun t => upperRoot (t * μ) (kt d t)) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((ht.pow 2).mul (Qm_lim d μ)).add_const 1
  have hv : (0 : ℝ) ^ 2 * ((μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 72) + 1 = 1 := by ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  unfold Qm
  field_simp
  ring

def Um (d : Fin 3 → ℝ) (μ t : ℝ) : ℝ :=
  (upperRoot (t * μ) (kt d t) - 1) + Real.sqrt (upperRoot (t * μ) (kt d t) ^ 2 - 1)

theorem Umt_lim (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (fun t => Um d μ t / t) (𝓝[>] 0) (𝓝 (Real.sqrt (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 6)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (ht.mul (Qm_lim d μ)).add (((Qm_lim d μ).mul ((upper_lim_m d μ).add_const 1)).sqrt)
  have hv : (0 : ℝ) * ((μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 72) +
      Real.sqrt ((μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 72 * (1 + 1)) =
        Real.sqrt (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 6 := by
    rw [show (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 72 * (1 + 1) =
        (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 6 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htp : 0 < t := Set.mem_Ioi.1 ht
  have ht0 : t ≠ 0 := htp.ne'
  have hsq : Real.sqrt (Qm d μ t * (upperRoot (t * μ) (kt d t) + 1)) =
      Real.sqrt (upperRoot (t * μ) (kt d t) ^ 2 - 1) / t := by
    rw [show Qm d μ t * (upperRoot (t * μ) (kt d t) + 1) = (upperRoot (t * μ) (kt d t) ^ 2 - 1) / t ^ 2 by
        unfold Qm; field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq htp.le]
  rw [hsq]
  unfold Um Qm
  field_simp

theorem Um_lim (d : Fin 3 → ℝ) (μ : ℝ) : Tendsto (Um d μ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.mul (Umt_lim d μ)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
  field_simp

theorem long_wave_rate (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (fun t => waveRate (t * μ) (fun j => t * d j) / t) (𝓝[>] 0)
      (𝓝 (Real.sqrt (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 6)) := by
  have hU := Um_lim d μ
  have hUt := Umt_lim d μ
  have hlow := hUt.mul ((tendsto_const_nhds.add hU).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0))
  rw [show (1 : ℝ) + 0 = 1 by ring, inv_one, mul_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hUt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mass_ev μ] with t ht hm
    have htp : 0 < t := Set.mem_Ioi.1 ht
    obtain ⟨-, hu, -⟩ := factors_explicit (t * μ) hm (kt d t)
    have hU0 : 0 ≤ Um d μ t := by
      unfold Um
      have := Real.sqrt_nonneg (upperRoot (t * μ) (kt d t) ^ 2 - 1)
      linarith
    have e : waveRate (t * μ) (fun j => t * d j) = Real.log (1 + Um d μ t) := by
      rw [show (fun j => t * d j) = kt d t from rfl]
      unfold waveRate rate Um
      rw [abs_of_pos (by linarith)]
      ring_nf
    rw [e]
    have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + Um d μ t)
    have hfrac : Um d μ t / t * (1 + Um d μ t)⁻¹ = (1 - (1 + Um d μ t)⁻¹) / t := by
      have h1U : (1 + Um d μ t) ≠ 0 := by linarith
      field_simp
      ring
    rw [hfrac, div_le_div_iff_of_pos_right htp]
    exact hlog
  · filter_upwards [self_mem_nhdsWithin, mass_ev μ] with t ht hm
    have htp : 0 < t := Set.mem_Ioi.1 ht
    obtain ⟨-, hu, -⟩ := factors_explicit (t * μ) hm (kt d t)
    have e : waveRate (t * μ) (fun j => t * d j) = Real.log (1 + Um d μ t) := by
      rw [show (fun j => t * d j) = kt d t from rfl]
      unfold waveRate rate Um
      rw [abs_of_pos (by linarith)]
      ring_nf
    have hU0 : 0 ≤ Um d μ t := by
      unfold Um
      have := Real.sqrt_nonneg (upperRoot (t * μ) (kt d t) ^ 2 - 1)
      linarith
    rw [e, div_le_div_iff_of_pos_right htp]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Um d μ t)
    linarith

theorem long_wave_dispersion (d : Fin 3 → ℝ) (μ : ℝ) :
    Tendsto (fun t => (2 * waveRate (t * μ) (fun j => t * d j) / t) ^ 2) (𝓝[>] 0)
      (𝓝 (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + (μ / 3) ^ 2)) := by
  have h := ((long_wave_rate d μ).const_mul 2).pow 2
  have hv : (2 * (Real.sqrt (μ ^ 2 + 9 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) / 6)) ^ 2 =
      d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + (μ / 3) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hv] at h
  refine h.congr' (Eventually.of_forall (fun t => ?_))
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
