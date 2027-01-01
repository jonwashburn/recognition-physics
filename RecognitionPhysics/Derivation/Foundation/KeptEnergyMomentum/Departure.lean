import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.FourStateDispersion

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

noncomputable section

def momFlip0 (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![-k 0, k 1, k 2]

def momFlip1 (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![k 0, -k 1, k 2]

def momFlip2 (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![k 0, k 1, -k 2]

def momSwap01 (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![k 1, k 0, k 2]

def momSwap12 (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![k 0, k 2, k 1]

theorem waveRate_of_coeffs (m : ℝ) (k k' : Fin 3 → ℝ) (ha : qa m k' = qa m k) (hb : qb m k' = qb m k)
    (hc : qc m k' = qc m k) : waveRate m k' = waveRate m k := by
  unfold waveRate upperRoot
  rw [ha, hb, hc]

theorem coeffs_flip0 (m : ℝ) (k : Fin 3 → ℝ) :
    qa m (momFlip0 k) = qa m k ∧ qb m (momFlip0 k) = qb m k ∧ qc m (momFlip0 k) = qc m k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, momFlip0, neg_div, Real.cos_neg, Real.sin_neg]
    try ring

theorem coeffs_flip1 (m : ℝ) (k : Fin 3 → ℝ) :
    qa m (momFlip1 k) = qa m k ∧ qb m (momFlip1 k) = qb m k ∧ qc m (momFlip1 k) = qc m k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, momFlip1, neg_div, Real.cos_neg, Real.sin_neg]
    try ring

theorem coeffs_flip2 (m : ℝ) (k : Fin 3 → ℝ) :
    qa m (momFlip2 k) = qa m k ∧ qb m (momFlip2 k) = qb m k ∧ qc m (momFlip2 k) = qc m k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, momFlip2, neg_div, Real.cos_neg, Real.sin_neg]
    try ring

theorem coeffs_swap01 (m : ℝ) (k : Fin 3 → ℝ) :
    qa m (momSwap01 k) = qa m k ∧ qb m (momSwap01 k) = qb m k ∧ qc m (momSwap01 k) = qc m k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, momSwap01]
    try ring

theorem coeffs_swap12 (m : ℝ) (k : Fin 3 → ℝ) :
    qa m (momSwap12 k) = qa m k ∧ qb m (momSwap12 k) = qb m k ∧ qc m (momSwap12 k) = qc m k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, momSwap12]
    try ring

theorem cube_symmetric (m : ℝ) (k : Fin 3 → ℝ) :
    waveRate m (momFlip0 k) = waveRate m k ∧ waveRate m (momFlip1 k) = waveRate m k ∧ waveRate m (momFlip2 k) = waveRate m k ∧
      waveRate m (momSwap01 k) = waveRate m k ∧ waveRate m (momSwap12 k) = waveRate m k := by
  obtain ⟨a0, b0, c0⟩ := coeffs_flip0 m k
  obtain ⟨a1, b1, c1⟩ := coeffs_flip1 m k
  obtain ⟨a2, b2, c2⟩ := coeffs_flip2 m k
  obtain ⟨a3, b3, c3⟩ := coeffs_swap01 m k
  obtain ⟨a4, b4, c4⟩ := coeffs_swap12 m k
  exact ⟨waveRate_of_coeffs m k _ a0 b0 c0, waveRate_of_coeffs m k _ a1 b1 c1, waveRate_of_coeffs m k _ a2 b2 c2,
    waveRate_of_coeffs m k _ a3 b3 c3, waveRate_of_coeffs m k _ a4 b4 c4⟩

theorem no_odd_order (m : ℝ) (n : Fin 3 → ℝ) (t : ℝ) :
    waveRate m (fun j => -t * n j) = waveRate m (fun j => t * n j) := by
  refine waveRate_of_coeffs m _ _ ?_ ?_ ?_ <;>
  · simp [qa, qb, qc, cosSum, cosProd, A0, A1, A2, neg_mul, neg_div, Real.cos_neg, Real.sin_neg]
    try ring

theorem slower_iff (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) (E' : ℝ) (hE' : 0 ≤ E') :
    2 * waveRate m k < E' ↔ dispersion m k (Real.cosh (E' / 2)) < 0 := by
  obtain ⟨hl, hu, hf⟩ := factors_explicit m hm k
  have hqa := qa_neg m hm k
  have hupos : 0 < upperRoot m k := by linarith
  obtain ⟨hr0, hcosh, -, -⟩ := rate_spec (upperRoot m k) (by rw [abs_of_pos hupos]; exact hu)
  rw [abs_of_pos hupos] at hcosh
  have hC1 : 1 ≤ Real.cosh (E' / 2) := Real.one_le_cosh _
  have hpos : 0 < Real.cosh (E' / 2) - lowerRoot m k := by linarith
  rw [hf]
  have hr0' : 0 ≤ waveRate m k := hr0
  have key1 : upperRoot m k < Real.cosh (E' / 2) ↔ waveRate m k < E' / 2 := by
    have e : upperRoot m k = Real.cosh (waveRate m k) := hcosh.symm
    rw [e, Real.cosh_lt_cosh, abs_of_nonneg hr0', abs_of_nonneg (by linarith : (0 : ℝ) ≤ E' / 2)]
  have key : 2 * waveRate m k < E' ↔ upperRoot m k < Real.cosh (E' / 2) := by
    rw [key1]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h
    have h1 : 0 < Real.cosh (E' / 2) - upperRoot m k := by linarith
    have h2 : 0 < (Real.cosh (E' / 2) - lowerRoot m k) * (Real.cosh (E' / 2) - upperRoot m k) := mul_pos hpos h1
    nlinarith
  · intro h
    by_contra hle
    push_neg at hle
    have h1 : 0 ≤ upperRoot m k - Real.cosh (E' / 2) := by linarith
    have h2 : 0 ≤ (Real.cosh (E' / 2) - lowerRoot m k) * (upperRoot m k - Real.cosh (E' / 2)) := mul_nonneg hpos.le h1
    nlinarith

theorem light_axis_dispersion (κ w : ℝ) :
    dispersion 0 ![κ, 0, 0] w =
      -4 * ((3 + 2 * Real.cos (κ / 2) ^ 2) * w ^ 2 + 8 * Real.cos (κ / 2) * w + 3 * Real.cos (κ / 2) ^ 2 - 16) := by
  have hs := Real.sin_sq_add_cos_sq (κ / 2)
  have h2 : Real.sin κ = 2 * Real.sin (κ / 2) * Real.cos (κ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h3 : Real.cos κ = 2 * Real.cos (κ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  simp only [dispersion, cosProd, cosSum, A0, A1, A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_mul, add_zero]
  rw [h2, h3]
  linear_combination (4 * (2 * w + Real.cos (κ / 2)) ^ 2) * hs

theorem light_axis_root (κ : ℝ) :
    upperRoot 0 ![κ, 0, 0] =
      (-4 * Real.cos (κ / 2) + Real.sqrt (48 + 39 * Real.cos (κ / 2) ^ 2 - 6 * Real.cos (κ / 2) ^ 4)) /
        (3 + 2 * Real.cos (κ / 2) ^ 2) := by
  set c := Real.cos (κ / 2) with hc
  obtain ⟨hl, hu, hf⟩ := factors_explicit 0 (by norm_num) ![κ, 0, 0]
  set u := upperRoot 0 ![κ, 0, 0] with hu'
  set l := lowerRoot 0 ![κ, 0, 0] with hl'
  have hq : ∀ w : ℝ, (3 + 2 * c ^ 2) * w ^ 2 + 8 * c * w + 3 * c ^ 2 - 16 = -(qa 0 ![κ, 0, 0] / 4) * (w - l) * (w - u) := by
    intro w
    have := hf w
    rw [light_axis_dispersion] at this
    linarith
  have hA : 0 < 3 + 2 * c ^ 2 := by positivity

  set D := 48 + 39 * c ^ 2 - 6 * c ^ 4 with hD
  have hc2 : c ^ 2 ≤ 1 := by rw [hc]; nlinarith [Real.cos_sq_le_one (κ / 2)]
  have hD0 : 0 ≤ D := by nlinarith [sq_nonneg c]
  set r := (-4 * c + Real.sqrt D) / (3 + 2 * c ^ 2) with hr
  have hsq := Real.sq_sqrt hD0
  have hroot : (3 + 2 * c ^ 2) * r ^ 2 + 8 * c * r + 3 * c ^ 2 - 16 = 0 := by
    rw [hr]
    field_simp
    nlinarith [hsq]
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hA]
    have : (3 + 2 * c ^ 2 + 4 * c) ^ 2 ≤ D := by nlinarith [sq_nonneg (c - 1), sq_nonneg (c + 1), hc2]
    have h0 : 0 ≤ 3 + 2 * c ^ 2 + 4 * c := by nlinarith [sq_nonneg (c + 1)]
    have := Real.le_sqrt_of_sq_le this
    linarith [Real.sqrt_le_sqrt (le_refl D)]
  have hval := hq r
  rw [hroot] at hval
  have hqa := qa_neg 0 (by norm_num) ![κ, 0, 0]
  have hrl : 0 < r - l := by linarith
  have h0 : (r - l) * (r - u) = 0 := by
    have hq4 : qa 0 ![κ, 0, 0] / 4 ≠ 0 := by
      have := hqa.ne
      intro h
      apply this
      linarith
    have e : -(qa 0 ![κ, 0, 0] / 4) * ((r - l) * (r - u)) = 0 := by linarith [hval]
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (neg_eq_zero.1 h) hq4
    · exact h
  rcases mul_eq_zero.1 h0 with h | h
  · linarith
  · linarith

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
