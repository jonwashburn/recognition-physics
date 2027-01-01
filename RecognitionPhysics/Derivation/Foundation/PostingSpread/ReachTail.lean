import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.Reach

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Matrix

variable {n : ℕ}

theorem factorial_split (d j : ℕ) : d.factorial * j.factorial ≤ (d + j).factorial :=
  Nat.factorial_mul_factorial_dvd_factorial_add d j |> Nat.le_of_dvd (Nat.factorial_pos _)

noncomputable def expTail (y : ℝ) (d k : ℕ) : ℝ := if k < d then 0 else y ^ k / k.factorial

theorem expTail_nonneg {y : ℝ} (hy : 0 ≤ y) (d k : ℕ) : 0 ≤ expTail y d k := by
  unfold expTail; split_ifs <;> positivity

theorem expTail_le {y : ℝ} (hy : 0 ≤ y) (d k : ℕ) : expTail y d k ≤ y ^ k / k.factorial := by
  unfold expTail; split_ifs <;> [positivity; exact le_rfl]

theorem expTail_summable {y : ℝ} (hy : 0 ≤ y) (d : ℕ) : Summable (expTail y d) :=
  Summable.of_nonneg_of_le (expTail_nonneg hy d) (expTail_le hy d) (Real.summable_pow_div_factorial y)

theorem expTail_shift_le {y : ℝ} (hy : 0 ≤ y) (d j : ℕ) :
    expTail y d (j + d) ≤ y ^ d / d.factorial * (y ^ j / j.factorial) := by
  have h1 : ¬ (j + d < d) := by omega
  unfold expTail
  rw [if_neg h1]
  have hf : ((d.factorial : ℝ) * (j.factorial : ℝ)) ≤ ((j + d).factorial : ℝ) := by
    have h := factorial_split d j
    rw [Nat.add_comm d j] at h
    exact_mod_cast h
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have e : y ^ d / d.factorial * (y ^ j / j.factorial) = y ^ (j + d) / ((d.factorial : ℝ) * j.factorial) := by
    rw [pow_add]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (pow_nonneg hy _) (mul_pos hd hj) hf

theorem tail_le {y : ℝ} (hy : 0 ≤ y) (d : ℕ) : ∑' k, expTail y d k ≤ y ^ d / d.factorial * Real.exp y := by
  have hs := expTail_summable hy d
  rw [← hs.sum_add_tsum_nat_add d]
  have h0 : ∑ i ∈ Finset.range d, expTail y d i = 0 :=
    Finset.sum_eq_zero (fun i hi => by unfold expTail; rw [if_pos (Finset.mem_range.1 hi)])
  rw [h0, zero_add]
  have hsum2 : Summable (fun j => y ^ d / d.factorial * (y ^ j / j.factorial)) :=
    (Real.summable_pow_div_factorial y).mul_left _
  have hs' : Summable (fun j => expTail y d (j + d)) := (summable_nat_add_iff d).2 hs
  refine (hs'.tsum_le_tsum (expTail_shift_le hy d) hsum2).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem series_term_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {a : ℝ} (ha : 0 ≤ a) (hA : ReachOne A)
    (hrow : ∀ i, rowSum A i ≤ a) (t : ℝ) (i c : Fin (n + 1)) (k : ℕ) :
    ‖((t ^ k / k.factorial : ℝ) : ℂ) * (A ^ k) i c‖ ≤ expTail (a * |t|) (cellDist i c) k := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  unfold expTail
  by_cases hk : k < cellDist i c
  · rw [if_pos hk, reach_pow hA k i c hk, norm_zero, mul_zero]
  · rw [if_neg hk]
    have he := pow_entry_le ha hrow k i c
    have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc |t| ^ k / k.factorial * ‖(A ^ k) i c‖ ≤ |t| ^ k / k.factorial * a ^ k :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = (a * |t|) ^ k / k.factorial := by rw [mul_pow]; ring

theorem series_entry_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {a : ℝ} (ha : 0 ≤ a) (hA : ReachOne A)
    (hrow : ∀ i, rowSum A i ≤ a) (t : ℝ) (i c : Fin (n + 1)) :
    ‖∑' k, ((t ^ k / k.factorial : ℝ) : ℂ) * (A ^ k) i c‖ ≤
      (a * |t|) ^ cellDist i c / (cellDist i c).factorial * Real.exp (a * |t|) := by
  have hy : 0 ≤ a * |t| := by positivity
  have hb := series_term_le ha hA hrow t i c
  have hsum : Summable (fun k => ‖((t ^ k / k.factorial : ℝ) : ℂ) * (A ^ k) i c‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (expTail_summable hy (cellDist i c))
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum hb (expTail_summable hy (cellDist i c))).trans (tail_le hy (cellDist i c)))

theorem hop_series_entry_le (κ ħ t : ℝ) (i c : Fin (n + 1)) :
    ‖∑' k, ((t ^ k / k.factorial : ℝ) : ℂ) * (hopOff κ ħ ^ k) i c‖ ≤
      (2 * |κ / ħ| * |t|) ^ cellDist i c / (cellDist i c).factorial * Real.exp (2 * |κ / ħ| * |t|) :=
  series_entry_le (by positivity) (hopOff_reachOne κ ħ) (hopOff_rowSum_le κ ħ) t i c

end RecognitionPhysics.Derivation.Foundation.PostingSpread
