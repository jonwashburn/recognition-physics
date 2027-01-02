import RecognitionPhysics.Derivation.Constants.AlphaFormulaResiduals
import RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (partial_alpha delta_1)
open AlphaSeriesFreedom (first_step next_step)

/-- The subtraction in AlphaPrecisionHypothesis. -/
def precision (d : ℕ → ℝ) : ℕ → ℝ :=
  partial_alpha AlphaHigherOrder.alpha_seed (d 1) d

/-- Use the supplied eight-point gap in the same finite sum. Its
first step is firstOrder when d 1 = delta_1. -/
def spectral (d : ℕ → ℝ) : ℕ → ℝ :=
  partial_alpha AlphaHigherOrder.alpha_seed (AlphaHigherOrder.f_gap w8_from_eight_tick) d

/-- Higher orders, starting at index two. -/
def later (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, d (i + 2)

def separation : ℝ := f_gap - delta_1

theorem precision_succ (d : ℕ → ℝ) (n : ℕ) :
    precision d (n + 1) = AlphaHigherOrder.alpha_seed + later d n := by
  induction n with
  | zero => simp only [precision, zero_add, first_step, later,
      Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    unfold precision at *
    rw [next_step, ih, later, later, Finset.sum_range_succ]
    ring

theorem spectral_subtraction (d : ℕ → ℝ) (n : ℕ) :
    spectral d n = precision d n - (f_gap - d 1) := by
  rw [spectral, precision, same_gap, partial_alpha, partial_alpha]
  ring

theorem seed_difference : AlphaHigherOrder.alpha_seed - firstOrder = separation := by
  rw [firstOrder, same_gap, separation]
  ring

theorem spectral_succ {d : ℕ → ℝ} (hd : d 1 = delta_1) (n : ℕ) :
    spectral d (n + 1) = firstOrder + later d n := by
  rw [spectral_subtraction, hd, precision_succ, ← show separation = f_gap - delta_1 from rfl, ← seed_difference]
  ring

/-- If only the tail is shared, even changing the first term in the precision
convention has no effect after the first step. -/
theorem same_later {d e : ℕ → ℝ} (h : ∀ j, 2 ≤ j → d j = e j) (n : ℕ) :
    precision d (n + 1) = precision e (n + 1) := by
  rw [precision_succ, precision_succ, later, later]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h (i+2) (by omega)

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
