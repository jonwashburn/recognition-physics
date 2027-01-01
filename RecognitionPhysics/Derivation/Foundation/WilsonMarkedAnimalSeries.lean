import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases

namespace RecognitionPhysics.Derivation.Foundation.WilsonMarkedAnimalSeries

open scoped BigOperators
noncomputable section

private lemma nat_succ_pow_mul_geometric_le_choose
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (n.succ : ℝ) ^ k * r ^ n ≤
      (k.factorial : ℝ) * ((n + k).choose k : ℝ) * r ^ n := by
  have hpow : n.succ ^ k ≤ n.succ.ascFactorial k :=
    Nat.pow_succ_le_ascFactorial n.succ k
  have hfactorial : n.succ.ascFactorial k =
      k.factorial * (n + k).choose k := by
    simpa [Nat.succ_eq_add_one] using
      (Nat.ascFactorial_eq_factorial_mul_choose n k)
  have hpow_real : (n.succ : ℝ) ^ k ≤
      (n.succ.ascFactorial k : ℝ) := by
    exact_mod_cast hpow
  rw [hfactorial] at hpow_real
  have hrpow : 0 ≤ r ^ n := pow_nonneg hr n
  simpa [Nat.cast_mul] using mul_le_mul_of_nonneg_right hpow_real hrpow

private lemma norm_lt_one_of_nonneg_of_lt_one
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : ‖r‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1

theorem summable_nat_add_one_pow_mul_geometric
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) ^ k * r ^ n) := by
  simpa [Nat.succ_eq_add_one] using
    (show Summable (fun n : ℕ => (n.succ : ℝ) ^ k * r ^ n) from by
      have hrnorm : ‖r‖ < 1 := norm_lt_one_of_nonneg_of_lt_one hr hr1
      have hchoose : Summable (fun n : ℕ =>
          ((n + k).choose k : ℝ) * r ^ n) :=
        summable_choose_mul_geometric_of_norm_lt_one k hrnorm
      exact Summable.of_nonneg_of_le
        (fun n => by positivity)
        (fun n => by
          simpa [mul_assoc] using
            (nat_succ_pow_mul_geometric_le_choose k hr n))
        (hchoose.mul_left (k.factorial : ℝ)))

theorem tsum_nat_add_one_pow_mul_geometric_le
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (n + 1 : ℝ) ^ k * r ^ n ≤
      (k.factorial : ℝ) / (1 - r) ^ (k + 1) := by
  have hrnorm : ‖r‖ < 1 := norm_lt_one_of_nonneg_of_lt_one hr hr1
  have hchoose : Summable (fun n : ℕ =>
      ((n + k).choose k : ℝ) * r ^ n) :=
    summable_choose_mul_geometric_of_norm_lt_one k hrnorm
  have htarget : Summable (fun n : ℕ =>
      (n.succ : ℝ) ^ k * r ^ n) := by
    exact Summable.of_nonneg_of_le
      (fun n => by positivity)
      (fun n => by
        simpa [mul_assoc] using
          (nat_succ_pow_mul_geometric_le_choose k hr n))
      (hchoose.mul_left (k.factorial : ℝ))
  have hmajorant : Summable (fun n : ℕ =>
      (k.factorial : ℝ) * (((n + k).choose k : ℝ) * r ^ n)) :=
    hchoose.mul_left (k.factorial : ℝ)
  have hle :
      ∑' n : ℕ, (n.succ : ℝ) ^ k * r ^ n ≤
        ∑' n : ℕ, (k.factorial : ℝ) *
          (((n + k).choose k : ℝ) * r ^ n) := by
    exact htarget.tsum_le_tsum
      (fun n => by
        simpa [mul_assoc] using
          (nat_succ_pow_mul_geometric_le_choose k hr n)) hmajorant
  calc
    ∑' n : ℕ, (n + 1 : ℝ) ^ k * r ^ n
        = ∑' n : ℕ, (n.succ : ℝ) ^ k * r ^ n := by
          simp [Nat.succ_eq_add_one]
    _ ≤ ∑' n : ℕ, (k.factorial : ℝ) *
          (((n + k).choose k : ℝ) * r ^ n) := hle
    _ = (k.factorial : ℝ) *
          (∑' n : ℕ, ((n + k).choose k : ℝ) * r ^ n) := by
          exact hchoose.tsum_mul_left (k.factorial : ℝ)
    _ = (k.factorial : ℝ) * (1 / (1 - r) ^ (k + 1)) := by
          rw [tsum_choose_mul_geometric_of_norm_lt_one k hrnorm]
    _ = (k.factorial : ℝ) / (1 - r) ^ (k + 1) := by
          ring

theorem tsum_geometric_le_from_zero_degree
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, r ^ n ≤ 1 / (1 - r) := by
  simpa using
    (tsum_nat_add_one_pow_mul_geometric_le (k := 0) hr hr1)

def markedAnimalRatio (j : ℕ) (eta : ℝ) : ℝ :=
  80 * (16 : ℝ) ^ j * eta

theorem markedAnimalRatio_nonneg
    (j : ℕ) {eta : ℝ} (heta : 0 ≤ eta) :
    0 ≤ markedAnimalRatio j eta := by
  unfold markedAnimalRatio
  positivity

theorem markedAnimalRatio_le_one_fiftieth
    {j : ℕ} {eta : ℝ} (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 400000000) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    markedAnimalRatio j eta ≤ 1 / 50 := by
  interval_cases j <;> norm_num [markedAnimalRatio] at * <;> nlinarith

private lemma markedAnimalRatio_lt_one
    {j : ℕ} {eta : ℝ} (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 400000000) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    markedAnimalRatio j eta < 1 := by
  exact (markedAnimalRatio_le_one_fiftieth heta0 heta hj1 hj4).trans_lt
    (by norm_num)

theorem summable_marked_animal_series
    {j : ℕ} {eta : ℝ} (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 400000000) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    Summable (fun n : ℕ =>
      (n + 1 : ℝ) ^ (4 * j) * (markedAnimalRatio j eta) ^ n) := by
  apply summable_nat_add_one_pow_mul_geometric (k := 4 * j)
  · exact markedAnimalRatio_nonneg j heta0
  · exact markedAnimalRatio_lt_one heta0 heta hj1 hj4

theorem tsum_marked_animal_series_le
    {j : ℕ} {eta : ℝ} (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 400000000) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ∑' n : ℕ, (n + 1 : ℝ) ^ (4 * j) *
        (markedAnimalRatio j eta) ^ n ≤
      (4 * j).factorial /
        (1 - markedAnimalRatio j eta) ^ (4 * j + 1) := by
  exact tsum_nat_add_one_pow_mul_geometric_le (k := 4 * j)
    (markedAnimalRatio_nonneg j heta0)
    (markedAnimalRatio_lt_one heta0 heta hj1 hj4)

theorem marked_animal_constant_le
    {j : ℕ} {eta : ℝ} (heta0 : 0 ≤ eta)
    (heta : eta ≤ 1 / 400000000) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    20 ^ j * 500 ^ j * eta *
          (∑' n : ℕ, (n + 1 : ℝ) ^ (4 * j) *
            (markedAnimalRatio j eta) ^ n) ≤
      20 ^ j * 500 ^ j * eta *
        ((4 * j).factorial : ℝ) / (1 - 1 / 50) ^ (4 * j + 1) := by
  have hratio := markedAnimalRatio_le_one_fiftieth heta0 heta hj1 hj4
  have hseries := tsum_marked_animal_series_le heta0 heta hj1 hj4
  have hden : 0 < 1 - (1 / 50 : ℝ) := by norm_num
  have hpowden :
      (1 - (1 / 50 : ℝ)) ^ (4 * j + 1) ≤
        (1 - markedAnimalRatio j eta) ^ (4 * j + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hfactorial : 0 ≤ ((4 * j).factorial : ℝ) := by positivity
  have htail :
      ((4 * j).factorial : ℝ) /
          (1 - markedAnimalRatio j eta) ^ (4 * j + 1) ≤
        ((4 * j).factorial : ℝ) /
          (1 - (1 / 50 : ℝ)) ^ (4 * j + 1) := by
    exact div_le_div_of_nonneg_left hfactorial (pow_pos hden _) hpowden
  have hpref : 0 ≤ (20 : ℝ) ^ j * 500 ^ j * eta := by positivity
  calc
    20 ^ j * 500 ^ j * eta *
          (∑' n : ℕ, (n + 1 : ℝ) ^ (4 * j) *
            (markedAnimalRatio j eta) ^ n)
        ≤ 20 ^ j * 500 ^ j * eta *
            (((4 * j).factorial : ℝ) /
              (1 - markedAnimalRatio j eta) ^ (4 * j + 1)) := by
          exact mul_le_mul_of_nonneg_left hseries hpref
    _ ≤ 20 ^ j * 500 ^ j * eta *
          (((4 * j).factorial : ℝ) /
            (1 - (1 / 50 : ℝ)) ^ (4 * j + 1)) := by
          exact mul_le_mul_of_nonneg_left htail hpref
    _ = 20 ^ j * 500 ^ j * eta *
          ((4 * j).factorial : ℝ) / (1 - 1 / 50) ^ (4 * j + 1) := by
          ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonMarkedAnimalSeries
