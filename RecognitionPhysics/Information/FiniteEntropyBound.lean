import Mathlib

open scoped BigOperators

namespace RecognitionPhysics
namespace Information

noncomputable section

theorem finite_entropy_le_log_card {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : (∑ i, p i) = 1) :
    (∑ i, Real.negMulLog (p i)) ≤ Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast hn
  have hnRne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hweight : (∑ i : Fin n, (1 : ℝ) / n) = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hnRne]
  have hJensen :
      (∑ i : Fin n, ((1 : ℝ) / n) •
        Real.negMulLog ((n : ℝ) * p i)) ≤
        Real.negMulLog (∑ i : Fin n, ((1 : ℝ) / n) • ((n : ℝ) * p i)) := by
    exact Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset (Fin n)))
      (w := fun _ : Fin n => (1 : ℝ) / n)
      (p := fun i : Fin n => (n : ℝ) * p i)
      (fun _ _ => le_of_lt (div_pos zero_lt_one hnR))
      hweight
      (fun i _ => Set.mem_Ici.mpr (mul_nonneg (Nat.cast_nonneg _) (hp_nonneg i)))
  have hcenter :
      (∑ i : Fin n, ((1 : ℝ) / n) • ((n : ℝ) * p i)) = 1 := by
    simp only [smul_eq_mul]
    calc
      (∑ i : Fin n, ((1 : ℝ) / n) * ((n : ℝ) * p i)) = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hnRne]
      _ = 1 := hp_sum
  rw [hcenter, Real.negMulLog_one] at hJensen
  have hterm (i : Fin n) :
      ((1 : ℝ) / n) • Real.negMulLog ((n : ℝ) * p i) =
        Real.negMulLog (p i) - p i * Real.log (n : ℝ) := by
    rw [Real.negMulLog_mul]
    simp only [smul_eq_mul]
    unfold Real.negMulLog
    field_simp [hnRne]
    ring
  have hleft :
      (∑ i : Fin n, ((1 : ℝ) / n) •
        Real.negMulLog ((n : ℝ) * p i)) =
        (∑ i, Real.negMulLog (p i)) - Real.log (n : ℝ) := by
    calc
      (∑ i : Fin n, ((1 : ℝ) / n) •
          Real.negMulLog ((n : ℝ) * p i)) =
          ∑ i, (Real.negMulLog (p i) - p i * Real.log (n : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterm i
      _ = (∑ i, Real.negMulLog (p i)) - ∑ i, p i * Real.log (n : ℝ) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i, Real.negMulLog (p i)) - Real.log (n : ℝ) := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [hleft] at hJensen
  linarith

end
end Information
end RecognitionPhysics
