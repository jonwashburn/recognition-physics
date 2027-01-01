import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.ShiftAndPlace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Finset

theorem row_sq_sum (N : ℕ) : ∑ i ∈ range (N + 1), N.choose i ^ 2 = (2 * N).choose N := by
  have h := Nat.add_choose_eq N N N
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => N.choose i * N.choose j)] at h
  rw [two_mul, h]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.choose_symm hi', sq]

theorem row_pair_sum (M : ℕ) :
    ∑ i ∈ range (M + 1), (M + 1).choose i * (M + 1).choose (i + 1) = (2 * (M + 1)).choose M := by
  have h := Nat.add_choose_eq (M + 1) (M + 1) M
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (M + 1).choose i * (M + 1).choose j)] at h
  rw [two_mul, h]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  congr 1
  have h1 : M - i ≤ M + 1 := by omega
  rw [← Nat.choose_symm h1]
  congr 1
  omega

theorem row_moment2 (M : ℕ) :
    ∑ i ∈ range (M + 2), i ^ 2 * (M + 1).choose i ^ 2 = (M + 1) ^ 2 * (2 * M).choose M := by
  rw [Finset.sum_range_succ', ← row_sq_sum M, Finset.mul_sum]
  simp only [Nat.zero_pow (by norm_num : 0 < 2), zero_mul, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := Nat.add_one_mul_choose_eq M i
  calc (i + 1) ^ 2 * (M + 1).choose (i + 1) ^ 2 = ((M + 1).choose (i + 1) * (i + 1)) ^ 2 := by ring
    _ = ((M + 1) * M.choose i) ^ 2 := by rw [h]
    _ = (M + 1) ^ 2 * M.choose i ^ 2 := by ring

theorem row_moment1 (N : ℕ) :
    2 * ∑ i ∈ range (N + 1), i * N.choose i ^ 2 = N * ∑ i ∈ range (N + 1), N.choose i ^ 2 := by
  have hr := Finset.sum_range_reflect (fun i => i * N.choose i ^ 2) (N + 1)
  have hr' : ∑ j ∈ range (N + 1), (N - j) * N.choose j ^ 2 = ∑ j ∈ range (N + 1), j * N.choose j ^ 2 := by
    rw [← hr]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm hj']
  rw [two_mul]
  nth_rewrite 1 [← hr']
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← add_mul, Nat.sub_add_cancel hj']

theorem central_step (M : ℕ) :
    (M + 1) * (2 * (M + 1)).choose (M + 1) = 2 * (2 * M + 1) * (2 * M).choose M := by
  have h := Nat.succ_mul_centralBinom_succ M
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact h

theorem pair_step (M : ℕ) :
    (2 * (M + 1)).choose M * (M + 2) = (2 * (M + 1)).choose (M + 1) * (M + 1) := by
  have h := Nat.choose_succ_right_eq (2 * (M + 1)) M
  have h2 : 2 * (M + 1) - M = M + 2 := by omega
  rw [h2] at h
  have hs : (2 * (M + 1)).choose M = (2 * (M + 1)).choose (M + 2) := by
    rw [← Nat.choose_symm (by omega : M + 2 ≤ 2 * (M + 1))]
    congr 1; omega
  rw [hs]
  have h3 := Nat.choose_succ_right_eq (2 * (M + 1)) (M + 1)
  have h4 : 2 * (M + 1) - (M + 1) = M + 1 := by omega
  rw [h4] at h3
  exact h3

noncomputable def rowNorm (M : ℕ) : ℝ := ((2 * (M + 1)).choose (M + 1) : ℝ)

theorem rowNorm_pos (M : ℕ) : 0 < rowNorm M := by
  unfold rowNorm
  exact_mod_cast Nat.choose_pos (by omega)

noncomputable def pascalProfile (M : ℕ) (i : ℕ) : ℝ := ((M + 1).choose i : ℝ) / Real.sqrt (rowNorm M)

noncomputable def pascalPosting (M : ℕ) : Fin (M + 2) → ℂ := fun i => (pascalProfile M i : ℂ)

theorem pascalProfile_sq (M : ℕ) (i : ℕ) :
    pascalProfile M i ^ 2 = ((M + 1).choose i : ℝ) ^ 2 / rowNorm M := by
  unfold pascalProfile
  rw [div_pow, Real.sq_sqrt (rowNorm_pos M).le]

theorem norm_pascal_sq (M : ℕ) (i : Fin (M + 2)) :
    ‖pascalPosting M i‖ ^ 2 = ((M + 1).choose (i : ℕ) : ℝ) ^ 2 / rowNorm M := by
  unfold pascalPosting
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pascalProfile_sq]

theorem sum_window (M : ℕ) (f : ℕ → ℝ) : ∑ i : Fin (M + 2), f (i : ℕ) = ∑ i ∈ range (M + 2), f i :=
  Fin.sum_univ_eq_sum_range f (M + 2)

theorem pascal_count (M : ℕ) : count (pascalPosting M) = 1 := by
  unfold count
  simp only [norm_pascal_sq]
  rw [sum_window M (fun i => ((M + 1).choose i : ℝ) ^ 2 / rowNorm M), ← Finset.sum_div]
  have h := row_sq_sum (M + 1)
  have h' : (∑ i ∈ range (M + 2), ((M + 1).choose i : ℝ) ^ 2) = rowNorm M := by
    unfold rowNorm; exact_mod_cast h
  rw [h', div_self (rowNorm_pos M).ne']

theorem pascal_meanPlace (M : ℕ) : meanPlace (pascalPosting M) = ((M + 1 : ℕ) : ℝ) / 2 := by
  unfold meanPlace place
  simp only [norm_pascal_sq]
  rw [sum_window M (fun i => (i : ℝ) * (((M + 1).choose i : ℝ) ^ 2 / rowNorm M))]
  have h := row_moment1 (M + 1)
  rw [row_sq_sum] at h
  have h' : 2 * (∑ i ∈ range (M + 2), (i : ℝ) * ((M + 1).choose i : ℝ) ^ 2) = ((M + 1 : ℕ) : ℝ) * rowNorm M := by
    unfold rowNorm; exact_mod_cast h
  have hs : (∑ i ∈ range (M + 2), (i : ℝ) * (((M + 1).choose i : ℝ) ^ 2 / rowNorm M)) =
      (∑ i ∈ range (M + 2), (i : ℝ) * ((M + 1).choose i : ℝ) ^ 2) / rowNorm M := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs]
  have hn := (rowNorm_pos M).ne'
  field_simp
  linarith

theorem placeSpread_eq {n : ℕ} {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) :
    placeSpread ψ = (∑ i, place i ^ 2 * ‖ψ i‖ ^ 2) - meanPlace ψ ^ 2 := by
  have h1 : (∑ i, ‖ψ i‖ ^ 2) = 1 := hψ
  have hm : meanPlace ψ = ∑ i, place i * ‖ψ i‖ ^ 2 := rfl
  unfold placeSpread
  have hexp : ∀ i, (place i - meanPlace ψ) ^ 2 * ‖ψ i‖ ^ 2 = place i ^ 2 * ‖ψ i‖ ^ 2 -
      2 * meanPlace ψ * (place i * ‖ψ i‖ ^ 2) + meanPlace ψ ^ 2 * ‖ψ i‖ ^ 2 := fun i => by ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← hm, h1]
  ring

theorem pascal_placeSpread (M : ℕ) :
    placeSpread (pascalPosting M) = ((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1)) := by
  rw [placeSpread_eq (pascal_count M), pascal_meanPlace]
  unfold place
  simp only [norm_pascal_sq]
  rw [sum_window M (fun i => (i : ℝ) ^ 2 * (((M + 1).choose i : ℝ) ^ 2 / rowNorm M))]
  have h2 : (∑ i ∈ range (M + 2), (i : ℝ) ^ 2 * ((M + 1).choose i : ℝ) ^ 2) =
      ((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * M).choose M : ℝ) := by exact_mod_cast row_moment2 M
  have hs : (∑ i ∈ range (M + 2), (i : ℝ) ^ 2 * (((M + 1).choose i : ℝ) ^ 2 / rowNorm M)) =
      (∑ i ∈ range (M + 2), (i : ℝ) ^ 2 * ((M + 1).choose i : ℝ) ^ 2) / rowNorm M := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hc : ((M + 1 : ℕ) : ℝ) * rowNorm M = 2 * (2 * (M : ℝ) + 1) * ((2 * M).choose M : ℝ) := by
    unfold rowNorm; exact_mod_cast central_step M
  have hn := (rowNorm_pos M).ne'
  have hc' : ((2 * M).choose M : ℝ) = ((M : ℝ) + 1) * rowNorm M / (2 * (2 * (M : ℝ) + 1)) := by
    push_cast at hc
    rw [eq_div_iff (by positivity)]
    linarith
  rw [hs, h2, hc']
  push_cast
  field_simp
  ring

theorem pascal_shiftRead (M : ℕ) : shiftRead (pascalPosting M) = (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) : ℝ) := by
  unfold shiftRead ip
  rw [Fin.sum_univ_succ, shift_zero, mul_zero, zero_add]
  simp only [shift_succ, pascalPosting, Complex.conj_ofReal]
  have hsum : (∑ j : Fin (M + 1), (pascalProfile M (j.succ : ℕ) : ℂ) * (pascalProfile M (j.castSucc : ℕ) : ℂ)) =
      ((∑ j ∈ range (M + 1), pascalProfile M (j + 1) * pascalProfile M j : ℝ) : ℂ) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun j => (pascalProfile M (j + 1) : ℂ) * (pascalProfile M j : ℂ)) (M + 1)]
    exact Finset.sum_congr rfl (fun j _ => by simp [Fin.val_succ])
  rw [hsum]
  congr 1
  have hpt : ∀ j, pascalProfile M (j + 1) * pascalProfile M j =
      ((M + 1).choose j : ℝ) * ((M + 1).choose (j + 1) : ℝ) / rowNorm M := by
    intro j
    unfold pascalProfile
    rw [div_mul_div_comm, Real.mul_self_sqrt (rowNorm_pos M).le]
    ring
  simp only [hpt]
  rw [← Finset.sum_div]
  have hT : (∑ j ∈ range (M + 1), ((M + 1).choose j : ℝ) * ((M + 1).choose (j + 1) : ℝ)) =
      ((2 * (M + 1)).choose M : ℝ) := by exact_mod_cast row_pair_sum M
  have hP : ((2 * (M + 1)).choose M : ℝ) * ((M + 2 : ℕ) : ℝ) = rowNorm M * ((M + 1 : ℕ) : ℝ) := by
    unfold rowNorm; exact_mod_cast pair_step M
  rw [hT]
  have hn := (rowNorm_pos M).ne'
  have h2 : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

theorem pascal_ratio (M : ℕ) :
    ‖shiftRead (pascalPosting M)‖ ^ 2 * (2 * (M : ℝ) + 3) =
      (2 * (M : ℝ) + 1) * (4 * placeSpread (pascalPosting M) * (1 - ‖shiftRead (pascalPosting M)‖ ^ 2)) := by
  rw [pascal_shiftRead, pascal_placeSpread, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  field_simp
  ring

theorem spread_law_sharp (κ : ℝ) (hκ : κ < 1) :
    ∃ (n : ℕ) (ψ : Fin (n + 1) → ℂ), count ψ = 1 ∧
      κ * (4 * placeSpread ψ * (1 - ‖shiftRead ψ‖ ^ 2)) < ‖shiftRead ψ‖ ^ 2 := by

  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - κ))
  refine ⟨M + 1, pascalPosting M, pascal_count M, ?_⟩
  set Q := 4 * placeSpread (pascalPosting M) * (1 - ‖shiftRead (pascalPosting M)‖ ^ 2)
  have hr := pascal_ratio M
  have hX : 0 < placeSpread (pascalPosting M) := by
    rw [pascal_placeSpread]; positivity
  have ht : ‖shiftRead (pascalPosting M)‖ < 1 := by
    rw [pascal_shiftRead, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_lt_one (by positivity)]; push_cast; linarith
  have ht0 : 0 ≤ ‖shiftRead (pascalPosting M)‖ := norm_nonneg _
  have hQ : 0 < Q := by
    have : 0 < 1 - ‖shiftRead (pascalPosting M)‖ ^ 2 := by nlinarith
    positivity
  have h1κ : 0 < 1 - κ := by linarith
  have hMκ : 1 < (1 - κ) * (M : ℝ) := by
    rw [div_lt_iff₀ h1κ] at hM; linarith

  have hk : κ * (2 * (M : ℝ) + 3) < 2 * (M : ℝ) + 1 := by nlinarith
  have hpos : 0 < 2 * (M : ℝ) + 3 := by positivity
  have : κ * Q * (2 * (M : ℝ) + 3) < ‖shiftRead (pascalPosting M)‖ ^ 2 * (2 * (M : ℝ) + 3) := by
    rw [hr]; nlinarith
  exact lt_of_mul_lt_mul_right this hpos.le

end RecognitionPhysics.Derivation.Foundation.PostingSpread
