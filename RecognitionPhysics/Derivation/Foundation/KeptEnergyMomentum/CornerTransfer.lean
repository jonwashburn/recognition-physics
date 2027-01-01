import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.RestTransfer

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

noncomputable section

def cornerSeq (x : ℝ) (τ : ℕ) : ℝ := if Even τ then (x⁻¹) ^ (τ / 2 + 1) else 0

theorem cornerSeq_zero (x : ℝ) : cornerSeq x 0 = x⁻¹ := by simp [cornerSeq]
theorem cornerSeq_one (x : ℝ) : cornerSeq x 1 = 0 := by simp [cornerSeq]

theorem cornerSeq_shift (x : ℝ) (n : ℕ) : cornerSeq x (n + 2) = x⁻¹ * cornerSeq x n := by
  unfold cornerSeq
  by_cases h : Even n
  · rw [if_pos (by rcases h with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩), if_pos h,
      show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega, pow_succ]
    ring
  · have h' : ¬ Even (n + 2) := by
      rintro ⟨r, hr⟩
      exact h ⟨r - 1, by omega⟩
    rw [if_neg h', if_neg h, mul_zero]

def cornerConv (x : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.range (t + 1), cornerSeq x (t - s) * f s

theorem cornerConv_solves (x : ℝ) (hx : x ≠ 0) (f : ℕ → ℝ) :
    x * cornerConv x f 0 = f 0 ∧ x * cornerConv x f 1 = f 1 ∧
      ∀ t : ℕ, x * cornerConv x f (t + 2) - cornerConv x f t = f (t + 2) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp only [cornerConv, zero_add, Finset.sum_range_one, Nat.sub_self, cornerSeq_zero]
    field_simp
  · simp only [cornerConv, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self,
      show (1 : ℕ) - 0 = 1 from rfl, cornerSeq_zero, cornerSeq_one, zero_add]
    field_simp
    ring
  · have hsplit2 : cornerConv x f (t + 2) = ∑ s ∈ Finset.range (t + 1), cornerSeq x (t + 2 - s) * f s +
        cornerSeq x 1 * f (t + 1) + cornerSeq x 0 * f (t + 2) := by
      unfold cornerConv
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      congr 2
      · congr 1
        rw [show t + 2 - (t + 1) = 1 by omega]
      · rw [show t + 2 - (t + 2) = 0 by omega]
    have hbulk : x * ∑ s ∈ Finset.range (t + 1), cornerSeq x (t + 2 - s) * f s -
        ∑ s ∈ Finset.range (t + 1), cornerSeq x (t - s) * f s = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hst : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      rw [show t + 2 - s = (t - s) + 2 by omega, cornerSeq_shift]
      field_simp
      ring
    have hconv : cornerConv x f t = ∑ s ∈ Finset.range (t + 1), cornerSeq x (t - s) * f s := rfl
    rw [hsplit2, hconv, cornerSeq_zero, cornerSeq_one]
    have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    linear_combination hbulk + f (t + 2) * hxi

theorem cornerChain_unique (x : ℝ) (hx : x ≠ 0) (f c : ℕ → ℝ) (h0 : x * c 0 = f 0) (h1 : x * c 1 = f 1)
    (h2 : ∀ t : ℕ, x * c (t + 2) - c t = f (t + 2)) : ∀ t : ℕ, c t = cornerConv x f t := by
  obtain ⟨g0, g1, g2⟩ := cornerConv_solves x hx f
  have key : ∀ t : ℕ, c t = cornerConv x f t ∧ c (t + 1) = cornerConv x f (t + 1) := by
    intro t
    induction t with
    | zero =>
      exact ⟨mul_left_cancel₀ hx (h0.trans g0.symm), mul_left_cancel₀ hx (h1.trans g1.symm)⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a := h2 n
      have b := g2 n
      rw [ih.1] at a
      have : x * c (n + 2) = x * cornerConv x f (n + 2) := by linarith
      exact mul_left_cancel₀ hx this
  exact fun t => (key t).1

def cornerModeE (x : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  Real.sqrt x⁻¹ * ∑ i ∈ S, (if Even i then v i * (x⁻¹) ^ (i / 2) else 0)

def cornerModeO (x : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  x⁻¹ * ∑ i ∈ S, (if Even i then 0 else v i * (x⁻¹) ^ (i / 2))

theorem cornerSeq_split (x : ℝ) (i j : ℕ) :
    cornerSeq x (i + j) = x⁻¹ * ((if Even i then (x⁻¹) ^ (i / 2) else 0) * (if Even j then (x⁻¹) ^ (j / 2) else 0)) +
      x⁻¹ ^ 2 * ((if Even i then 0 else (x⁻¹) ^ (i / 2)) * (if Even j then 0 else (x⁻¹) ^ (j / 2))) := by
  unfold cornerSeq
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
  · have hi : Even (2 * a) := ⟨a, by omega⟩
    have hj : Even (2 * b) := ⟨b, by omega⟩
    have hs : Even (2 * a + 2 * b) := ⟨a + b, by omega⟩
    simp only [hi, hj, hs, ↓reduceIte, show (2 * a + 2 * b) / 2 + 1 = a + b + 1 by omega,
      show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]
    ring
  · have hi : Even (2 * a) := ⟨a, by omega⟩
    have hj : ¬ Even (2 * b + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨b, by omega⟩
    have hs : ¬ Even (2 * a + (2 * b + 1)) := by rw [Nat.not_even_iff_odd]; exact ⟨a + b, by omega⟩
    simp only [hi, hj, hs, ↓reduceIte]
    ring
  · have hi : ¬ Even (2 * a + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨a, by omega⟩
    have hj : Even (2 * b) := ⟨b, by omega⟩
    have hs : ¬ Even (2 * a + 1 + 2 * b) := by rw [Nat.not_even_iff_odd]; exact ⟨a + b, by omega⟩
    simp only [hi, hj, hs, ↓reduceIte]
    ring
  · have hi : ¬ Even (2 * a + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨a, by omega⟩
    have hj : ¬ Even (2 * b + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨b, by omega⟩
    have hs : Even (2 * a + 1 + (2 * b + 1)) := ⟨a + b + 1, by omega⟩
    simp only [hi, hj, hs, ↓reduceIte, show (2 * a + 1 + (2 * b + 1)) / 2 + 1 = a + b + 2 by omega,
      show (2 * a + 1) / 2 = a by omega, show (2 * b + 1) / 2 = b by omega]
    ring

theorem corner_form_is_gram (x : ℝ) (hx : 0 < x) (S S' : Finset ℕ) (v w : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S', v i * w j * cornerSeq x (i + j) =
      cornerModeE x S v * cornerModeE x S' w + cornerModeO x S v * cornerModeO x S' w := by
  have sq : Real.sqrt x⁻¹ * Real.sqrt x⁻¹ = x⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hx.le)
  have e : cornerModeE x S v * cornerModeE x S' w + cornerModeO x S v * cornerModeO x S' w =
      (Real.sqrt x⁻¹ * Real.sqrt x⁻¹) * ((∑ i ∈ S, (if Even i then v i * (x⁻¹) ^ (i / 2) else 0)) *
        (∑ j ∈ S', (if Even j then w j * (x⁻¹) ^ (j / 2) else 0))) +
      x⁻¹ ^ 2 * ((∑ i ∈ S, (if Even i then 0 else v i * (x⁻¹) ^ (i / 2))) *
        (∑ j ∈ S', (if Even j then 0 else w j * (x⁻¹) ^ (j / 2)))) := by
    unfold cornerModeE cornerModeO
    ring
  rw [e, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cornerSeq_split]
  split_ifs <;> ring

theorem corner_transfer_is_scalar (x : ℝ) (S S' : Finset ℕ) (v w : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S', v i * w j * cornerSeq x (i + j + 2) =
      x⁻¹ * ∑ i ∈ S, ∑ j ∈ S', v i * w j * cornerSeq x (i + j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cornerSeq_shift]
  ring

theorem corner_contraction_iff (x : ℝ) (hx : 0 < x) :
    (∀ (S : Finset ℕ) (v : ℕ → ℝ), ∑ i ∈ S, ∑ j ∈ S, v i * v j * cornerSeq x (i + j + 2) ≤
        ∑ i ∈ S, ∑ j ∈ S, v i * v j * cornerSeq x (i + j)) ↔ 1 ≤ x := by
  constructor
  · intro h
    have h0 := h {0} (fun _ => 1)
    simp only [Finset.sum_singleton, mul_one, zero_add, cornerSeq_shift, cornerSeq_zero] at h0
    by_contra hlt
    push_neg at hlt
    have hi : 1 < x⁻¹ := one_lt_inv_iff₀.2 ⟨hx, hlt⟩
    have hp : 0 < x⁻¹ := inv_pos.2 hx
    nlinarith
  · intro h1 S v
    rw [corner_transfer_is_scalar, corner_form_is_gram x hx]
    have hi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hp : 0 ≤ x⁻¹ := (inv_pos.2 hx).le
    nlinarith [mul_self_nonneg (cornerModeE x S v), mul_self_nonneg (cornerModeO x S v)]

def cornerK : Fin 3 → ℝ := ![Real.pi, Real.pi, Real.pi]

theorem corner_coeffs (m : ℝ) : qa m cornerK = -44 - 4 * m ∧ qb m cornerK = 0 ∧ qc m cornerK = (m + 12) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [qa, cosSum, A0, A1, A2, cornerK, Real.cos_pi_div_two]
    ring
  · simp [qb, cosProd, A0, A1, A2, cornerK, Real.cos_pi_div_two]
  · simp [qc, cosSum, cosProd, cornerK, Real.cos_pi_div_two]
    ring

theorem corner_two_le_add_inv (y : ℝ) (hy : 0 < y) : 2 ≤ y + y⁻¹ := by
  have e : y + y⁻¹ - 2 = (y - 1) ^ 2 * y⁻¹ := by
    field_simp
    ring
  have := mul_nonneg (sq_nonneg (y - 1)) (inv_pos.2 hy).le
  linarith

theorem cornerFactor_is_the_dispersions (m : ℝ) (hm : -3 < m) :
    Real.exp (-(2 * rate (upperRoot m cornerK))) = (11 + m)⁻¹ ∧
      Real.exp (-(2 * rate (lowerRoot m cornerK))) = (11 + m)⁻¹ ∧ 0 < (11 + m)⁻¹ ∧ (11 + m)⁻¹ ≤ 1 := by
  have h11 : 0 < 11 + m := by linarith
  have h11' : (11 + m) ≠ 0 := h11.ne'
  set s := Real.sqrt (11 + m) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h11
  have hss : s ^ 2 = 11 + m := Real.sq_sqrt h11.le
  have hs1 : 1 ≤ s := by nlinarith
  set y := s⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hs0
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hy2 : y ^ 2 = (11 + m)⁻¹ := by rw [hy, inv_pow, hss]
  obtain ⟨ea, eb, ec⟩ := corner_coeffs m
  obtain ⟨hl, hu, hf⟩ := factors_explicit m hm cornerK
  have hsum : y + y⁻¹ = (12 + m) / s := by
    rw [hy, inv_inv]
    field_simp
    linarith [hss]
  have hsq : (y + y⁻¹) ^ 2 = (12 + m) ^ 2 / (11 + m) := by rw [hsum, div_pow, hss]
  have hroot : ∀ w : ℝ, w ^ 2 = (y + y⁻¹) ^ 2 / 4 → dispersion m cornerK w = 0 := by
    intro w hw
    rw [disp_eq, ea, eb, ec, hw, hsq]
    field_simp
    ring
  have hwp : upperRoot m cornerK = (y + y⁻¹) / 2 := by
    have hr := hroot ((y + y⁻¹) / 2) (by ring)
    rw [hf] at hr
    have hge : 1 ≤ (y + y⁻¹) / 2 := by
      have := corner_two_le_add_inv y hy0
      linarith
    rcases mul_eq_zero.1 hr with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (qa_neg m hm cornerK).ne
      · exfalso; linarith
    · linarith
  have hwm : lowerRoot m cornerK = ((-y) + (-y)⁻¹) / 2 := by
    have hr := hroot (((-y) + (-y)⁻¹) / 2) (by rw [inv_neg]; ring)
    rw [hf] at hr
    have hle : ((-y) + (-y)⁻¹) / 2 ≤ -1 := by
      have := corner_two_le_add_inv y hy0
      rw [inv_neg]
      linarith
    rcases mul_eq_zero.1 hr with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (qa_neg m hm cornerK).ne
      · linarith
    · exfalso; linarith
  refine ⟨?_, ?_, inv_pos.2 h11, inv_le_one_of_one_le₀ (by linarith)⟩
  · rw [hwp, rest_factor_of_tick y hy0.ne' (by rw [abs_of_pos hy0]; exact hy1), hy2]
  · rw [hwm, rest_factor_of_tick (-y) (neg_ne_zero.2 hy0.ne') (by rw [abs_neg, abs_of_pos hy0]; exact hy1),
      neg_sq, hy2]

def faceK : Fin 3 → ℝ := ![0, Real.pi, Real.pi]

theorem face_coeffs (m : ℝ) : qa m faceK = -36 - 4 * m ∧ qb m faceK = 0 ∧ qc m faceK = (m + 10) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [qa, cosSum, A0, A1, A2, faceK, Real.cos_pi_div_two]
    ring
  · simp [qb, cosProd, A0, A1, A2, faceK, Real.cos_pi_div_two]
  · simp [qc, cosSum, cosProd, faceK, Real.cos_pi_div_two]
    ring

theorem faceFactor_is_the_dispersions (m : ℝ) (hm : -3 < m) :
    Real.exp (-(2 * rate (upperRoot m faceK))) = (9 + m)⁻¹ ∧
      Real.exp (-(2 * rate (lowerRoot m faceK))) = (9 + m)⁻¹ ∧ 0 < (9 + m)⁻¹ ∧ (9 + m)⁻¹ ≤ 1 := by
  have h9 : 0 < 9 + m := by linarith
  have h9' : (9 + m) ≠ 0 := h9.ne'
  set s := Real.sqrt (9 + m) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h9
  have hss : s ^ 2 = 9 + m := Real.sq_sqrt h9.le
  have hs1 : 1 ≤ s := by nlinarith
  set y := s⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hs0
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hy2 : y ^ 2 = (9 + m)⁻¹ := by rw [hy, inv_pow, hss]
  obtain ⟨ea, eb, ec⟩ := face_coeffs m
  obtain ⟨hl, hu, hf⟩ := factors_explicit m hm faceK
  have hsum : y + y⁻¹ = (10 + m) / s := by
    rw [hy, inv_inv]
    field_simp
    linarith [hss]
  have hsq : (y + y⁻¹) ^ 2 = (10 + m) ^ 2 / (9 + m) := by rw [hsum, div_pow, hss]
  have hroot : ∀ w : ℝ, w ^ 2 = (y + y⁻¹) ^ 2 / 4 → dispersion m faceK w = 0 := by
    intro w hw
    rw [disp_eq, ea, eb, ec, hw, hsq]
    field_simp
    ring
  have hwp : upperRoot m faceK = (y + y⁻¹) / 2 := by
    have hr := hroot ((y + y⁻¹) / 2) (by ring)
    rw [hf] at hr
    have hge : 1 ≤ (y + y⁻¹) / 2 := by
      have := corner_two_le_add_inv y hy0
      linarith
    rcases mul_eq_zero.1 hr with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (qa_neg m hm faceK).ne
      · exfalso; linarith
    · linarith
  have hwm : lowerRoot m faceK = ((-y) + (-y)⁻¹) / 2 := by
    have hr := hroot (((-y) + (-y)⁻¹) / 2) (by rw [inv_neg]; ring)
    rw [hf] at hr
    have hle : ((-y) + (-y)⁻¹) / 2 ≤ -1 := by
      have := corner_two_le_add_inv y hy0
      rw [inv_neg]
      linarith
    rcases mul_eq_zero.1 hr with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (qa_neg m hm faceK).ne
      · linarith
    · exfalso; linarith
  refine ⟨?_, ?_, inv_pos.2 h9, inv_le_one_of_one_le₀ (by linarith)⟩
  · rw [hwp, rest_factor_of_tick y hy0.ne' (by rw [abs_of_pos hy0]; exact hy1), hy2]
  · rw [hwm, rest_factor_of_tick (-y) (neg_ne_zero.2 hy0.ne') (by rw [abs_neg, abs_of_pos hy0]; exact hy1),
      neg_sq, hy2]

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
