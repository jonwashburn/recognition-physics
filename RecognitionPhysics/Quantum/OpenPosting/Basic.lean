import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Quantum.OpenPosting

open ComplexConjugate

inductive Answer
  | same
  | inversion
  | reflection
  | both
  deriving DecidableEq

noncomputable def Answer.credit : Answer → ℂ → ℂ
  | .same, a => a
  | .inversion, a => a⁻¹
  | .reflection, a => conj a
  | .both, a => (conj a)⁻¹

noncomputable def entries (c : Answer) (a : ℂ) : ℂ := a * c.credit a

theorem entries_same (a : ℂ) : entries .same a = a ^ 2 := by
  simp [entries, Answer.credit, sq]

theorem entries_inversion {a : ℂ} (ha : a ≠ 0) : entries .inversion a = 1 := by
  simp [entries, Answer.credit, ha]

theorem entries_reflection (a : ℂ) : entries .reflection a = (Complex.normSq a : ℂ) := by
  simp [entries, Answer.credit, Complex.mul_conj]

theorem entries_both (a : ℂ) : entries .both a = a / conj a := by
  simp [entries, Answer.credit, div_eq_mul_inv]

theorem entries_both_normSq {a : ℂ} (ha : a ≠ 0) : Complex.normSq (entries .both a) = 1 := by
  rw [entries_both, Complex.normSq_div, Complex.normSq_conj]
  exact div_self (Complex.normSq_pos.mpr ha).ne'

def IsCount (c : Answer) : Prop :=
  (∀ a : ℂ, a ≠ 0 → (entries c a).im = 0 ∧ 0 < (entries c a).re) ∧ entries c 1 ≠ entries c 2

theorem reflection_is_a_count : IsCount .reflection := by
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [entries_reflection, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Complex.normSq_pos.mpr ha⟩
  · rw [entries_reflection, entries_reflection, Ne, Complex.ofReal_inj]
    norm_num [Complex.normSq_apply]

private theorem one_add_I_ne_zero : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem entries_both_one_add_I : entries .both (1 + Complex.I) = Complex.I := by
  have hc : conj (1 + Complex.I) = 1 - Complex.I := by
    rw [map_add, map_one, Complex.conj_I, ← sub_eq_add_neg]
  have hne : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  rw [entries_both, hc, div_eq_iff hne, mul_sub, mul_one, ← sq, Complex.I_sq]
  ring

theorem only_the_reflection_counts (c : Answer) : IsCount c ↔ c = .reflection := by
  constructor
  · intro h
    cases c with
    | same =>
        exfalso
        have := (h.1 Complex.I Complex.I_ne_zero).2
        norm_num [entries, Answer.credit] at this
    | inversion =>
        exfalso
        exact h.2 (by rw [entries_inversion one_ne_zero, entries_inversion two_ne_zero])
    | reflection => rfl
    | both =>
        exfalso
        have := (h.1 (1 + Complex.I) one_add_I_ne_zero).1
        rw [entries_both_one_add_I, Complex.I_im] at this
        exact one_ne_zero this
  · rintro rfl
    exact reflection_is_a_count

noncomputable def recordCount {ι : Type*} (s : Finset ι) (a : ι → ℂ) : ℝ := Complex.normSq (∑ h ∈ s, a h)

theorem two_paths (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (a * conj b).re :=
  Complex.normSq_add a b

theorem two_paths_polar (r s θ φ : ℝ) :
    Complex.normSq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      r ^ 2 + s ^ 2 + 2 * r * s * Real.cos (θ - φ) := by
  have h1 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h3 : ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = s * Real.cos φ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h4 : ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im = s * Real.sin φ := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, h1, h2, h3, h4, Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq φ

noncomputable def visibility (r s : ℝ) : ℝ := 2 * r * s / (r ^ 2 + s ^ 2)

theorem two_paths_fringe (r s θ φ : ℝ) (h : r ^ 2 + s ^ 2 ≠ 0) :
    Complex.normSq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + (s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (r ^ 2 + s ^ 2) * (1 + visibility r s * Real.cos (θ - φ)) := by
  rw [two_paths_polar, visibility, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ h]

theorem visibility_le_one (r s : ℝ) (h : r ^ 2 + s ^ 2 ≠ 0) : visibility r s ≤ 1 := by
  have hpos : 0 < r ^ 2 + s ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [visibility, div_le_one hpos]
  nlinarith [sq_nonneg (r - s)]

theorem visibility_eq_one_iff (r s : ℝ) (h : r ^ 2 + s ^ 2 ≠ 0) : visibility r s = 1 ↔ r = s := by
  rw [visibility, div_eq_one_iff_eq h]
  constructor
  · intro h'
    have hsq : (r - s) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
  · rintro rfl
    ring

theorem no_third_order_adding (a b c : ℂ) :
    Complex.normSq (a + b + c) - Complex.normSq (a + b) - Complex.normSq (a + c) - Complex.normSq (b + c)
      + Complex.normSq a + Complex.normSq b + Complex.normSq c = 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

noncomputable def overlap {m : ℕ} (e f : Fin m → ℂ) : ℂ := ∑ o, e o * conj (f o)

theorem marked_two_paths {m : ℕ} (a b : ℂ) (e f : Fin m → ℂ) :
    ∑ o, Complex.normSq (a * e o + b * f o) =
      Complex.normSq a * (∑ o, Complex.normSq (e o)) + Complex.normSq b * (∑ o, Complex.normSq (f o)) +
        2 * (a * conj b * overlap e f).re := by
  have key : ∀ o, Complex.normSq (a * e o + b * f o) =
      Complex.normSq a * Complex.normSq (e o) + Complex.normSq b * Complex.normSq (f o) +
        2 * (a * conj b * (e o * conj (f o))).re := by
    intro o
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, map_mul,
      show a * e o * (conj b * conj (f o)) = a * conj b * (e o * conj (f o)) by ring]
  have hsum : ∑ o, 2 * (a * conj b * (e o * conj (f o))).re = 2 * (a * conj b * overlap e f).re := by
    rw [overlap, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun o _ => key o), Finset.sum_add_distrib, Finset.sum_add_distrib, hsum,
    ← Finset.mul_sum, ← Finset.mul_sum]

theorem different_records_remove_the_adding {m : ℕ} (a b : ℂ) (e f : Fin m → ℂ)
    (he : ∑ o, Complex.normSq (e o) = 1) (hf : ∑ o, Complex.normSq (f o) = 1) (h0 : overlap e f = 0) :
    ∑ o, Complex.normSq (a * e o + b * f o) = Complex.normSq a + Complex.normSq b := by
  rw [marked_two_paths, he, hf, h0]
  simp

theorem same_record_keeps_the_adding {m : ℕ} (a b : ℂ) (e : Fin m → ℂ) (he : ∑ o, Complex.normSq (e o) = 1) :
    ∑ o, Complex.normSq (a * e o + b * e o) = Complex.normSq (a + b) := by
  have h : ∀ o, a * e o + b * e o = (a + b) * e o := fun o => by ring
  simp only [h, Complex.normSq_mul, ← Finset.mul_sum, he, mul_one]

theorem real_debit_light_reads_one {x : ℝ} (hx : x ≠ 0) : entries .both (x : ℂ) = 1 := by
  rw [entries_both, Complex.conj_ofReal, div_self (Complex.ofReal_ne_zero.mpr hx)]

theorem real_clock_mod_two {x : ℝ} (h : x ^ 8 = 1) : x ^ 2 = 1 := by
  have hprod : (x ^ 2 - 1) * ((x ^ 2 + 1) * (x ^ 4 + 1)) = 0 := by
    have e : (x ^ 2 - 1) * ((x ^ 2 + 1) * (x ^ 4 + 1)) = x ^ 8 - 1 := by ring
    rw [e, h, sub_self]
  have hpos : (x ^ 2 + 1) * (x ^ 4 + 1) ≠ 0 := by positivity
  have h2 := (mul_eq_zero.mp hprod).resolve_right hpos
  linarith

theorem clock_turn_needs_complex :
    (∀ x : ℝ, x ^ 8 = 1 → x ^ 2 = 1) ∧ Complex.I ^ 8 = 1 ∧ Complex.I ^ 2 ≠ 1 := by
  refine ⟨fun x h => real_clock_mod_two h, ?_, ?_⟩
  · have : Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 := by ring
    rw [this, Complex.I_sq]
    norm_num
  · rw [Complex.I_sq]
    norm_num

def TheCreditIsTheReflection (credit : ℂ → ℂ) : Prop := ∀ a, credit a = conj a

def ACreditAnswersTheSummedDebit {ι : Type*} (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ s a, count s a = Complex.normSq (∑ h ∈ s, a h)

theorem given_the_reflection_the_count_is_the_square {credit : ℂ → ℂ} (h : TheCreditIsTheReflection credit)
    (a : ℂ) : a * credit a = (Complex.normSq a : ℂ) := by
  rw [h, Complex.mul_conj]

theorem given_the_summed_debit_two_paths {ι : Type*} [DecidableEq ι] {count : Finset ι → (ι → ℂ) → ℝ}
    (h : ACreditAnswersTheSummedDebit count) {i j : ι} (hij : i ≠ j) (a : ι → ℂ) :
    count {i, j} a = Complex.normSq (a i) + Complex.normSq (a j) + 2 * (a i * conj (a j)).re := by
  rw [h, Finset.sum_pair hij, Complex.normSq_add]

theorem recordCount_meets_the_summed_debit {ι : Type*} :
    ACreditAnswersTheSummedDebit (recordCount (ι := ι)) := fun _ _ => rfl

end RecognitionPhysics.Quantum.OpenPosting
