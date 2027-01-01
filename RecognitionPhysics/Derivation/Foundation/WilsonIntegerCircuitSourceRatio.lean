import RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection

/-!
# A finite source ratio

The reduction retains its stated algebraic assumptions. Its use in
a particular statistical system requires a separate identification.
-/

namespace RecognitionPhysics.Derivation.Foundation.WilsonIntegerCircuitSourceRatio

open Finset
open scoped BigOperators
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def circuitPairing (c : κ → ι → ℤ) (w : κ → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ k, w k * (∑ i, x i * (c k i : ℝ)) * (∑ i, y i * (c k i : ℝ))

private theorem integer_abs_le_square (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : (1 : ℤ) ≤ |n| := by
      have hp : (0 : ℤ) < |n| := abs_pos.mpr hn
      omega
    have h' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h
    nlinarith [sq_nonneg (|(n : ℝ)| - 1), sq_abs (n : ℝ)]

theorem circuitPairing_self_nonneg (c : κ → ι → ℤ) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (x : ι → ℝ) : 0 ≤ circuitPairing c w x x := by
  apply Finset.sum_nonneg
  intro k _
  have h := mul_nonneg (hw k) (sq_nonneg (∑ i, x i * (c k i : ℝ)))
  nlinarith

theorem circuitPairing_source_ratio (c : κ → ι → ℤ) (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (n : ι → ℤ) (H : ι → ℝ)
    (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : ∀ k, (∑ i, |(c k i : ℝ)|) ≤ K)
    (hH : ∀ i, |H i| ≤ B) :
    |circuitPairing c w (fun i => (n i : ℝ)) H| ≤
      circuitPairing c w (fun i => (n i : ℝ)) (fun i => (n i : ℝ)) * K * B := by
  have hpair (k : κ) : |∑ i, H i * (c k i : ℝ)| ≤ K * B := by
    calc
      _ ≤ ∑ i, |H i * (c k i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, B * |(c k i : ℝ)| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hH i) (abs_nonneg _)
      _ = B * ∑ i, |(c k i : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ B * K := mul_le_mul_of_nonneg_left (hc k) hB
      _ = K * B := mul_comm _ _
  have hfreq (k : κ) :
      |∑ i, (n i : ℝ) * (c k i : ℝ)| ≤ (∑ i, (n i : ℝ) * (c k i : ℝ))^2 := by
    have he : (∑ i, (n i : ℝ) * (c k i : ℝ)) = ((∑ i, n i * c k i : ℤ) : ℝ) := by
      simp only [Int.cast_sum, Int.cast_mul]
    rw [he]
    exact integer_abs_le_square _
  unfold circuitPairing
  calc
    _ ≤ ∑ k, |w k * (∑ i, (n i : ℝ) * (c k i : ℝ)) *
        (∑ i, H i * (c k i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * (∑ i, (n i : ℝ) * (c k i : ℝ))^2 * (K * B) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfreq k) (hw k)) (hpair k)
        (abs_nonneg _) (mul_nonneg (hw k) (sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonIntegerCircuitSourceRatio
