import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Matrix

variable {n : ℕ}

def cellDist (i j : Fin (n + 1)) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

def ReachOne (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop := ∀ i j, 1 < cellDist i j → A i j = 0

theorem reach_pow {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : ReachOne A) :
    ∀ (k : ℕ) (i j : Fin (n + 1)), k < cellDist i j → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply]
    have : i ≠ j := by
      intro hij; subst hij; simp [cellDist] at h
    simp [this]
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : k < cellDist i l
    · rw [ih i l hl, zero_mul]
    · have hlj : 1 < cellDist l j := by
        simp only [cellDist] at h hl ⊢
        omega
      rw [hA l j hlj, mul_zero]

noncomputable def rowSum (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) : ℝ := ∑ j, ‖A i j‖

theorem entry_le_rowSum (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) : ‖A i j‖ ≤ rowSum A i := by
  unfold rowSum
  exact Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem pow_rowSum_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {a : ℝ} (ha : 0 ≤ a) (hA : ∀ i, rowSum A i ≤ a) :
    ∀ (k : ℕ) (i : Fin (n + 1)), rowSum (A ^ k) i ≤ a ^ k := by
  intro k
  induction k with
  | zero =>
    intro i
    unfold rowSum
    rw [pow_zero, pow_zero]
    have : ∑ j, ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j‖ = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
      · simp
    rw [this]
  | succ k ih =>
    intro i
    unfold rowSum
    rw [pow_succ]
    calc ∑ j, ‖(A ^ k * A) i j‖ ≤ ∑ j, ∑ l, ‖(A ^ k) i l‖ * ‖A l j‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl (fun l _ => norm_mul _ _)
      _ = ∑ l, ‖(A ^ k) i l‖ * rowSum A l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          unfold rowSum
          rw [Finset.mul_sum]
      _ ≤ ∑ l, ‖(A ^ k) i l‖ * a :=
          Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hA l) (norm_nonneg _))
      _ = rowSum (A ^ k) i * a := by unfold rowSum; rw [Finset.sum_mul]
      _ ≤ a ^ k * a := mul_le_mul_of_nonneg_right (ih i) ha
      _ = a ^ (k + 1) := by ring

theorem pow_entry_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {a : ℝ} (ha : 0 ≤ a) (hA : ∀ i, rowSum A i ≤ a)
    (k : ℕ) (i j : Fin (n + 1)) : ‖(A ^ k) i j‖ ≤ a ^ k :=
  (entry_le_rowSum _ i j).trans (pow_rowSum_le ha hA k i)

noncomputable def hopOff (κ ħ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if cellDist i j = 1 then Complex.I * κ / ħ else 0

theorem hopOff_reachOne (κ ħ : ℝ) : ReachOne (n := n) (hopOff κ ħ) := by
  intro i j h
  simp only [hopOff]
  rw [if_neg (by omega)]

theorem hopOff_rowSum_le (κ ħ : ℝ) (i : Fin (n + 1)) : rowSum (hopOff κ ħ) i ≤ 2 * |κ / ħ| := by
  unfold rowSum hopOff
  have hval : ‖Complex.I * (κ : ℂ) / (ħ : ℂ)‖ = |κ / ħ| := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div]
  have hterm : ∀ j : Fin (n + 1), ‖(if cellDist i j = 1 then Complex.I * (κ : ℂ) / (ħ : ℂ) else 0)‖ =
      if cellDist i j = 1 then |κ / ħ| else 0 := fun j => by split_ifs <;> simp [abs_div]
  simp only [hterm]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]

  have hcard : (Finset.univ.filter (fun j : Fin (n + 1) => cellDist i j = 1)).card ≤ 2 := by
    have hsub : Finset.univ.filter (fun j : Fin (n + 1) => cellDist i j = 1) ⊆
        (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℤ) = (i : ℤ) - 1)) ∪
          (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℤ) = (i : ℤ) + 1)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellDist, Finset.mem_union] at hj ⊢
      omega
    have h1 : (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℤ) = (i : ℤ) - 1)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext; omega
    have h2 : (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℤ) = (i : ℤ) + 1)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have habs : 0 ≤ |κ / ħ| := abs_nonneg _
  have : ((Finset.univ.filter (fun j : Fin (n + 1) => cellDist i j = 1)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  nlinarith

end RecognitionPhysics.Derivation.Foundation.PostingSpread
