import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RecognitionPhysics.Unification.NativeExteriorChargeSelection

open scoped BigOperators

def occupationMultiplicity (p : Fin 4) (q : Fin 3) : ℕ :=
  Nat.choose 3 p.val * Nat.choose 2 q.val

def evenMultiplicity (p : Fin 4) (q : Fin 3) : ℕ :=
  if (p.val + q.val) % 2 = 0 then occupationMultiplicity p q else 0

def totalDimension : ℕ :=
  ∑ p : Fin 4, ∑ q : Fin 3, evenMultiplicity p q

def fundamentalTrace (a b : ℝ) : ℝ := 3 * a + 2 * b

def centralCharge (a b t : ℝ) (p : Fin 4) (q : Fin 3) : ℝ :=
  (p.val : ℝ) * a + (q.val : ℝ) * b + t

def traceMoment (k : ℕ) (a b t : ℝ) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 3,
    (evenMultiplicity p q : ℝ) * centralCharge a b t p q ^ k

theorem totalDimension_eq_sixteen : totalDimension = 16 := by
  norm_num [totalDimension, evenMultiplicity, occupationMultiplicity,
    Fin.sum_univ_succ, Nat.choose]

theorem first_moment (a b t : ℝ) :
    traceMoment 1 a b t = 8 * fundamentalTrace a b + 16 * t := by
  norm_num [traceMoment, evenMultiplicity, occupationMultiplicity,
    centralCharge, fundamentalTrace, Fin.sum_univ_succ, Nat.choose]
  ring

theorem unshifted_cubic_moment (a b : ℝ) :
    traceMoment 3 a b 0 =
      2 * fundamentalTrace a b ^ 3 +
        6 * fundamentalTrace a b * (3 * a ^ 2 + 2 * b ^ 2) := by
  norm_num [traceMoment, evenMultiplicity, occupationMultiplicity,
    centralCharge, fundamentalTrace, Fin.sum_univ_succ, Nat.choose]
  ring

theorem unshifted_first_moment_zero_iff (a b : ℝ) :
    traceMoment 1 a b 0 = 0 ↔ fundamentalTrace a b = 0 := by
  rw [first_moment]
  simp [mul_eq_zero]

theorem half_trace_shift_first_moment_zero (a b : ℝ) :
    traceMoment 1 a b (-(fundamentalTrace a b) / 2) = 0 := by
  rw [first_moment]
  ring

theorem half_trace_shift_cubic_moment_zero (a b : ℝ) :
    traceMoment 3 a b (-(fundamentalTrace a b) / 2) = 0 := by
  norm_num [traceMoment, evenMultiplicity, occupationMultiplicity,
    centralCharge, fundamentalTrace, Fin.sum_univ_succ, Nat.choose]
  ring

theorem half_trace_shift_first_and_cubic_zero (a b : ℝ) :
    traceMoment 1 a b (-(fundamentalTrace a b) / 2) = 0 ∧
      traceMoment 3 a b (-(fundamentalTrace a b) / 2) = 0 :=
  ⟨half_trace_shift_first_moment_zero a b, half_trace_shift_cubic_moment_zero a b⟩

end RecognitionPhysics.Unification.NativeExteriorChargeSelection
