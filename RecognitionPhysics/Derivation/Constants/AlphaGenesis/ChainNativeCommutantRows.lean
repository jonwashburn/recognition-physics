import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeCommutantRows

abbrev Row (n : ℕ) := List (Fin n × ℤ)

def insertTerm {n : ℕ} (t : Fin n × ℤ) : Row n → Row n
  | [] => if t.2 = 0 then [] else [t]
  | u :: us =>
    if t.2 = 0 then u :: us
    else if t.1 < u.1 then t :: u :: us
    else if t.1 = u.1 then
      if t.2 + u.2 = 0 then us else (u.1, t.2 + u.2) :: us
    else u :: insertTerm t us

def normalize {n : ℕ} : Row n → Row n
  | [] => []
  | t :: ts => insertTerm t (normalize ts)

def scaleRow {n : ℕ} (c : ℤ) (r : Row n) : Row n :=
  r.map fun t => (t.1, c * t.2)

def substRows {m n : ℕ} (A : Fin m → Row n) : Row m → Row n
  | [] => []
  | t :: ts => scaleRow t.2 (A t.1) ++ substRows A ts

noncomputable def eval {n : ℕ} (r : Row n) (x : Fin n → ℂ) : ℂ :=
  (r.map fun t => (t.2 : ℂ) * x t.1).sum

@[simp] theorem eval_nil {n : ℕ} (x : Fin n → ℂ) : eval [] x = 0 := rfl

@[simp] theorem eval_cons {n : ℕ} (t : Fin n × ℤ) (r : Row n)
    (x : Fin n → ℂ) : eval (t :: r) x = (t.2 : ℂ) * x t.1 + eval r x := rfl

theorem eval_append {n : ℕ} (r s : Row n) (x : Fin n → ℂ) :
    eval (r ++ s) x = eval r x + eval s x := by
  simp [eval]

theorem eval_insertTerm {n : ℕ} (t : Fin n × ℤ) (r : Row n)
    (x : Fin n → ℂ) :
    eval (insertTerm t r) x = (t.2 : ℂ) * x t.1 + eval r x := by
  induction r with
  | nil => by_cases h : t.2 = 0 <;> simp [insertTerm, h]
  | cons u us ih =>
    by_cases hz : t.2 = 0
    · simp [insertTerm, hz]
    by_cases hlt : t.1 < u.1
    · simp [insertTerm, hz, hlt]
    by_cases he : t.1 = u.1
    · by_cases hs : t.2 + u.2 = 0
      · have hc : (t.2 : ℂ) + (u.2 : ℂ) = 0 := by exact_mod_cast hs
        rw [insertTerm, if_neg hz, if_neg hlt, if_pos he, if_pos hs]
        simp only [eval_cons]
        rw [he]
        linear_combination -(x u.1) * hc
      · rw [insertTerm, if_neg hz, if_neg hlt, if_pos he, if_neg hs]
        simp only [eval_cons, Int.cast_add]
        rw [he]
        ring
    · simp only [insertTerm, hz, hlt, he, if_false, eval_cons, ih]
      ring

theorem eval_normalize {n : ℕ} (r : Row n) (x : Fin n → ℂ) :
    eval (normalize r) x = eval r x := by
  induction r with
  | nil => rfl
  | cons t ts ih => simp only [normalize, eval_insertTerm, ih, eval_cons]

theorem eval_scaleRow {n : ℕ} (c : ℤ) (r : Row n) (x : Fin n → ℂ) :
    eval (scaleRow c r) x = (c : ℂ) * eval r x := by
  induction r with
  | nil => simp [scaleRow]
  | cons t ts ih =>
    simp only [scaleRow, List.map_cons, eval_cons] at *
    push_cast
    rw [ih]
    ring

theorem eval_substRows {m n : ℕ} (A : Fin m → Row n) (r : Row m)
    (x : Fin n → ℂ) :
    eval (substRows A r) x = eval r (fun i => eval (A i) x) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    simp only [substRows, eval_append, eval_scaleRow, eval_cons, ih]

theorem eval_zero {n : ℕ} (r : Row n) : eval r (fun _ => 0) = 0 := by
  induction r with
  | nil => rfl
  | cons t ts ih => simp [ih]

theorem eval_scale_input {n : ℕ} (c : ℂ) (r : Row n) (x : Fin n → ℂ) :
    eval r (fun j => c * x j) = c * eval r x := by
  induction r with
  | nil => simp
  | cons t ts ih => simp only [eval_cons, ih]; ring

theorem reconstruction_of_normalized_row {m n k : ℕ}
    (A : Fin m → Row n) (r : Row m) (p : Row k) (pick : Fin k → Fin n)
    (i : Fin n) (c : ℤ) (hc : (c : ℂ) ≠ 0)
    (hcert : normalize (substRows A r ++
      substRows (fun s => [(pick s, c)]) p) = [(i, c)])
    (x : Fin n → ℂ) (hx : ∀ j, eval (A j) x = 0) :
    x i = eval p (fun s => x (pick s)) := by
  have he := congrArg (fun row => eval row x) hcert
  dsimp only at he
  rw [eval_normalize, eval_append, eval_substRows, eval_substRows] at he
  simp only [hx, eval_zero, zero_add, eval_cons, eval_nil, add_zero] at he
  rw [eval_scale_input] at he
  exact (mul_left_cancel₀ hc he).symm

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeCommutantRows
