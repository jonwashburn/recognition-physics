import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Physics.WeakRead

open ComplexConjugate

def quartet {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n) : ℂ :=
  V i k * V j l * conj (V i l) * conj (V j k)

theorem row_orth {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (i j : Fin n) : ∑ k, V i k * conj (V j k) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hV) i) j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

theorem col_orth {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (k l : Fin n) : ∑ i, conj (V i k) * V i l = if k = l then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hV) k) l
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

theorem size_row_sum {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (i : Fin n) : ∑ k, Complex.normSq (V i k) = 1 := by
  have h := row_orth hV i i
  rw [if_pos rfl] at h
  simp only [Complex.mul_conj] at h
  exact_mod_cast h

theorem size_col_sum {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (k : Fin n) : ∑ i, Complex.normSq (V i k) = 1 := by
  have h := col_orth hV k k
  rw [if_pos rfl] at h
  have h' : ∑ i, ((Complex.normSq (V i k) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm, Complex.mul_conj]
  exact_mod_cast h'

def rephase {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => u i * V i k * w k

theorem unit_mul_conj {z : ℂ} (h : Complex.normSq z = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, h]; simp

theorem size_rephase {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) {u w : Fin n → ℂ}
    (hu : ∀ i, Complex.normSq (u i) = 1) (hw : ∀ k, Complex.normSq (w k) = 1) (i k : Fin n) :
    Complex.normSq (rephase V u w i k) = Complex.normSq (V i k) := by
  simp [rephase, Complex.normSq_mul, hu, hw]

theorem quartet_rephase {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) {u w : Fin n → ℂ}
    (hu : ∀ i, Complex.normSq (u i) = 1) (hw : ∀ k, Complex.normSq (w k) = 1) (i j k l : Fin n) :
    quartet (rephase V u w) i j k l = quartet V i j k l := by
  have e : quartet (rephase V u w) i j k l = quartet V i j k l * ((u i * conj (u i)) * (u j * conj (u j))
      * (w k * conj (w k)) * (w l * conj (w l))) := by
    simp only [quartet, rephase, Matrix.of_apply, map_mul]; ring
  rw [e, unit_mul_conj (hu i), unit_mul_conj (hu j), unit_mul_conj (hw k), unit_mul_conj (hw l)]; ring

theorem quartet_swap_cols {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n) :
    quartet V i j l k = conj (quartet V i j k l) := by
  simp only [quartet, map_mul, Complex.conj_conj]; ring

theorem quartet_swap_rows {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n) :
    quartet V j i k l = conj (quartet V i j k l) := by
  simp only [quartet, map_mul, Complex.conj_conj]; ring

theorem triangle_im (x0 x1 x2 : ℂ) (h : x0 + x1 + x2 = 0) :
    (x0 * conj x1).im = (x1 * conj x2).im ∧ (x1 * conj x2).im = (x2 * conj x0).im := by
  have h2 : x2 = -x0 - x1 := by linear_combination h
  subst h2
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im]
  constructor <;> ring

theorem triangle_heron (x0 x1 x2 : ℂ) (h : x0 + x1 + x2 = 0) :
    4 * (x0 * conj x1).im ^ 2 = 2 * (Complex.normSq x0 * Complex.normSq x1 + Complex.normSq x1 * Complex.normSq x2
      + Complex.normSq x2 * Complex.normSq x0) - Complex.normSq x0 ^ 2 - Complex.normSq x1 ^ 2
      - Complex.normSq x2 ^ 2 := by
  have h2 : x2 = -x0 - x1 := by linear_combination h
  subst h2
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im]
  ring

theorem phase_rows {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) {i j : Fin 3}
    (hij : i ≠ j) :
    (quartet V i j 0 1).im = (quartet V i j 1 2).im ∧ (quartet V i j 1 2).im = (quartet V i j 2 0).im := by
  have hs := row_orth hV i j
  rw [if_neg hij, Fin.sum_univ_three] at hs
  have t := triangle_im (V i 0 * conj (V j 0)) (V i 1 * conj (V j 1)) (V i 2 * conj (V j 2)) hs
  have e : ∀ k l : Fin 3, quartet V i j k l = (V i k * conj (V j k)) * conj (V i l * conj (V j l)) := by
    intro k l; simp only [quartet, map_mul, Complex.conj_conj]; ring
  rw [e 0 1, e 1 2, e 2 0]; exact t

theorem phase_cols {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) {k l : Fin 3}
    (hkl : k ≠ l) :
    (quartet V 0 1 k l).im = (quartet V 1 2 k l).im ∧ (quartet V 1 2 k l).im = (quartet V 2 0 k l).im := by
  have hs := col_orth hV l k
  rw [if_neg (Ne.symm hkl), Fin.sum_univ_three] at hs
  have hs' : V 0 k * conj (V 0 l) + V 1 k * conj (V 1 l) + V 2 k * conj (V 2 l) = 0 := by
    linear_combination hs
  have t := triangle_im _ _ _ hs'
  have e : ∀ i j : Fin 3, quartet V i j k l = (V i k * conj (V i l)) * conj (V j k * conj (V j l)) := by
    intro i j; simp only [quartet, map_mul, Complex.conj_conj]; ring
  rw [e 0 1, e 1 2, e 2 0]; exact t

def tickPhase (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ := (quartet V 0 1 0 1).im

theorem one_phase {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 3) :
    (quartet V a (a + 1) b (b + 1)).im = tickPhase V := by
  have hr := phase_rows hV (show (0 : Fin 3) ≠ 1 by decide)
  have key : ∀ b : Fin 3, (quartet V 0 1 b (b + 1)).im = tickPhase V := by
    intro b
    fin_cases b
    · rfl
    · exact hr.1.symm
    · exact (hr.1.trans hr.2).symm
  have hc := phase_cols hV (show b ≠ b + 1 by fin_cases b <;> decide)
  fin_cases a
  · exact key b
  · exact hc.1.symm.trans (key b)
  · exact ((hc.1.trans hc.2).symm).trans (key b)

theorem two_records_no_phase {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (quartet V 0 1 0 1).im = 0 := by
  have hs := row_orth hV 0 1
  rw [if_neg (by decide), Fin.sum_univ_two] at hs
  have h1 : V 0 1 * conj (V 1 1) = -(V 0 0 * conj (V 1 0)) := by linear_combination hs
  have e : quartet V 0 1 0 1 = (V 0 0 * conj (V 1 0)) * conj (V 0 1 * conj (V 1 1)) := by
    simp only [quartet, map_mul, Complex.conj_conj]; ring
  rw [e, h1, map_neg, mul_neg, Complex.neg_im, Complex.mul_conj]
  simp

theorem phase_from_sizes {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    let P := Complex.normSq (V 0 0) * Complex.normSq (V 1 0)
    let Q := Complex.normSq (V 0 1) * Complex.normSq (V 1 1)
    let R := Complex.normSq (V 0 2) * Complex.normSq (V 1 2)
    4 * tickPhase V ^ 2 = 2 * (P * Q + Q * R + R * P) - P ^ 2 - Q ^ 2 - R ^ 2 := by
  intro P Q R
  have hs := row_orth hV 0 1
  rw [if_neg (by decide), Fin.sum_univ_three] at hs
  have t := triangle_heron _ _ _ hs
  have e : quartet V 0 1 0 1 = (V 0 0 * conj (V 1 0)) * conj (V 0 1 * conj (V 1 1)) := by
    simp only [quartet, map_mul, Complex.conj_conj]; ring
  simp only [Complex.normSq_mul, Complex.normSq_conj] at t
  simp only [tickPhase, e, P, Q, R]
  linarith [t]

theorem nine_sizes_from_four {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    let s := fun i k => Complex.normSq (V i k)
    s 0 2 = 1 - s 0 0 - s 0 1 ∧ s 1 2 = 1 - s 1 0 - s 1 1 ∧ s 2 0 = 1 - s 0 0 - s 1 0 ∧
      s 2 1 = 1 - s 0 1 - s 1 1 ∧ s 2 2 = s 0 0 + s 0 1 + s 1 0 + s 1 1 - 1 := by
  intro s
  have r0 := size_row_sum hV 0; have r1 := size_row_sum hV 1; have r2 := size_row_sum hV 2
  have c0 := size_col_sum hV 0; have c1 := size_col_sum hV 1
  rw [Fin.sum_univ_three] at r0 r1 r2 c0 c1
  simp only [s]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

def tickMirror {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := V.map conj

theorem tickMirror_flips_phase (V : Matrix (Fin 3) (Fin 3) ℂ) : tickPhase (tickMirror V) = -tickPhase V := by
  have : quartet (tickMirror V) 0 1 0 1 = conj (quartet V 0 1 0 1) := by
    simp only [quartet, tickMirror, Matrix.map_apply, map_mul]
  simp [tickPhase, this]

theorem mirror_kept_no_phase (V : Matrix (Fin 3) (Fin 3) ℂ) {u w : Fin 3 → ℂ}
    (hu : ∀ i, Complex.normSq (u i) = 1) (hw : ∀ k, Complex.normSq (w k) = 1)
    (hkept : rephase (tickMirror V) u w = V) : tickPhase V = 0 := by
  have h1 : tickPhase V = tickPhase (tickMirror V) := by
    simp only [tickPhase]; rw [← quartet_rephase (tickMirror V) hu hw, hkept]
  rw [tickMirror_flips_phase] at h1
  linarith

def MirrorKept (V : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ u w : Fin 3 → ℂ, (∀ i, Complex.normSq (u i) = 1) ∧ (∀ k, Complex.normSq (w k) = 1) ∧
    rephase (tickMirror V) u w = V

def MirrorTie : Prop :=
  ∀ V : Matrix (Fin 3) (Fin 3) ℂ, V ∈ Matrix.unitaryGroup (Fin 3) ℂ → (tickPhase V ≠ 0 ↔ ¬ MirrorKept V)

theorem phase_breaks_mirror (V : Matrix (Fin 3) (Fin 3) ℂ) (h : tickPhase V ≠ 0) : ¬ MirrorKept V := by
  rintro ⟨u, w, hu, hw, hk⟩
  exact h (mirror_kept_no_phase V hu hw hk)

theorem mirrorTie_of_converse
    (hconv : ∀ V : Matrix (Fin 3) (Fin 3) ℂ, V ∈ Matrix.unitaryGroup (Fin 3) ℂ → tickPhase V = 0 → MirrorKept V) :
    MirrorTie := by
  intro V hV
  constructor
  · exact phase_breaks_mirror V
  · intro hnk h0; exact hnk (hconv V hV h0)

end RecognitionPhysics.Physics.WeakRead
