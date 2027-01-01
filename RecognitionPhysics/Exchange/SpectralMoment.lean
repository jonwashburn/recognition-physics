import Mathlib

/-!
# Rank and the third central moment

For a nonzero positive semidefinite matrix of rank strictly below half
the dimension, the eigenvalues have a positive third central moment.
The proof first treats a finite list of nonnegative numbers, counting
zeros in the mean. The spectral theorem then gives the matrix identity.
-/

namespace RecognitionPhysics.Exchange.SpectralMoment

open Finset

noncomputable section

variable {I : Type} [Fintype I]

/-- Cauchy-Schwarz applied on the support. -/
theorem support_bound (v : I → ℝ) :
    (∑ i, v i) ^ 2 ≤ (Fintype.card {i // v i ≠ 0} : ℝ) * ∑ i, v i ^ 2 := by
  classical
  let s := univ.filter fun i => v i ≠ 0
  have hs : (∑ i ∈ s, v i) = ∑ i, v i :=
    sum_filter_of_ne (fun _ _ h => h)
  have ht : (∑ i ∈ s, v i ^ 2) = ∑ i, v i ^ 2 :=
    sum_filter_of_ne (fun i _ h he => h (by rw [he]; norm_num))
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hs, ht] at h
  rw [Fintype.card_subtype]
  exact h

/-- Cauchy-Schwarz applied to the square roots and the three-halves powers. -/
theorem moment_bound (v : I → ℝ) (h : ∀ i, 0 ≤ v i) :
    (∑ i, v i ^ 2) ^ 2 ≤ (∑ i, v i) * (∑ i, v i ^ 3) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (v i))
    (fun i => Real.sqrt (v i) * v i)
  have h1 (i : I) : Real.sqrt (v i) * (Real.sqrt (v i) * v i) = v i ^ 2 := by
    rw [← mul_assoc, Real.mul_self_sqrt (h i), sq]
  have h2 (i : I) : (Real.sqrt (v i) * v i) ^ 2 = v i ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (h i)]
    ring
  simpa only [h1, h2, Real.sq_sqrt (h _)] using c

/-- The sum of cubed deviations from the arithmetic mean. -/
def centeredSum (v : I → ℝ) : ℝ :=
  ∑ i, (v i - (∑ j, v j) / (Fintype.card I : ℝ)) ^ 3

theorem centeredSum_eq (v : I → ℝ) (hn : (Fintype.card I : ℝ) ≠ 0) :
    centeredSum v =
      ((Fintype.card I : ℝ) ^ 2 * (∑ i, v i ^ 3) -
        3 * Fintype.card I * (∑ i, v i) * (∑ i, v i ^ 2) +
        2 * (∑ i, v i) ^ 3) / (Fintype.card I : ℝ) ^ 2 := by
  let m : ℝ := (∑ j, v j) / (Fintype.card I : ℝ)
  have expand (i : I) : (v i - m) ^ 3 =
      v i ^ 3 - (3 * m) * v i ^ 2 + (3 * m ^ 2) * v i - m ^ 3 := by ring
  change (∑ i, (v i - m) ^ 3) = _
  simp only [expand, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  dsimp [m]
  field_simp
  ring

theorem numerator_pos (n a b c : ℝ) (ha : 0 < a) (hb : 2 * a ^ 2 < n * b)
    (hc : b ^ 2 ≤ a * c) : 0 < n ^ 2 * c - 3 * n * a * b + 2 * a ^ 3 := by
  have e : 0 < (n * b - a ^ 2) * (n * b - 2 * a ^ 2) :=
    mul_pos (by nlinarith [sq_nonneg a]) (by linarith)
  have g := mul_le_mul_of_nonneg_left hc (sq_nonneg n)
  apply pos_of_mul_pos_right _ ha.le
  nlinarith only [e, g]

/-- A nonnegative, nonzero family with strictly fewer than half its entries
nonzero has a positive sum of centered cubes. -/
theorem centeredSum_pos (v : I → ℝ) (hn : ∀ i, 0 ≤ v i) (hne : v ≠ 0)
    (hs : 2 * Fintype.card {i // v i ≠ 0} < Fintype.card I) : 0 < centeredSum v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have ha : 0 < ∑ j, v j := sum_pos' (fun j _ => hn j)
    ⟨i, mem_univ _, lt_of_le_of_ne (hn i) (Ne.symm hi)⟩
  have hb : 0 < ∑ j, v j ^ 2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have ht : 2 * (Fintype.card {i // v i ≠ 0} : ℝ) < Fintype.card I := by
    exact_mod_cast hs
  have hdim : 0 < (Fintype.card I : ℝ) := lt_of_le_of_lt (by positivity) ht
  rw [centeredSum_eq v hdim.ne']
  apply div_pos _ (pow_pos hdim 2)
  apply numerator_pos _ _ _ _ ha _ (moment_bound v hn)
  have g := mul_lt_mul_of_pos_right ht hb
  linarith only [g, support_bound v]

open Matrix
open scoped Matrix ComplexOrder

variable [DecidableEq I]

/-- Subtract the mean eigenvalue from the diagonal. -/
def centered (A : Matrix I I ℂ) : Matrix I I ℂ :=
  A - (A.trace / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ)

theorem trace_conjugation (U : unitary (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    trace (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U B) = trace B := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, unitary.coe_star_mul_self, one_mul]

theorem centered_trace_conjugation (U : unitary (Matrix I I ℂ)) (B : Matrix I I ℂ) :
    trace (centered (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U B) ^ 3) =
      trace (centered B ^ 3) := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have h : centered (f B) = f (centered B) := by
    unfold centered
    rw [map_sub, map_smul, map_one, show trace (f B) = trace B from trace_conjugation U B]
  change trace (centered (f B) ^ 3) = _
  rw [h, ← map_pow]
  exact trace_conjugation U _

theorem centered_trace_diagonal (v : I → ℝ) :
    trace (centered (diagonal (fun i => (v i : ℂ))) ^ 3) = (centeredSum v : ℂ) := by
  have h : centered (diagonal (fun i => (v i : ℂ))) =
      diagonal (fun i => ((v i - (∑ j, v j) / (Fintype.card I : ℝ) : ℝ) : ℂ)) := by
    unfold centered
    rw [trace_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    funext i
    simp [Complex.ofReal_sum]
  rw [h, diagonal_pow, trace_diagonal, centeredSum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.pow_apply, Complex.ofReal_pow]

/-- For Hermitian matrices this trace is real and equals the sum over the
eigenvalues with multiplicities. -/
theorem centered_trace_eq_sum {A : Matrix I I ℂ} (h : A.IsHermitian) :
    trace (centered A ^ 3) = (centeredSum h.eigenvalues : ℂ) := by
  calc
    trace (centered A ^ 3) = trace (centered (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ)
      h.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ h.eigenvalues))) ^ 3) :=
        congrArg (fun B => trace (centered B ^ 3)) h.spectral_theorem
    _ = _ := (centered_trace_conjugation _ _).trans (centered_trace_diagonal _)

theorem eigenvalue_sum_pos {A : Matrix I I ℂ} (h : A.PosSemidef) (hne : A ≠ 0)
    (hr : 2 * A.rank < Fintype.card I) : 0 < centeredSum h.isHermitian.eigenvalues := by
  rw [h.isHermitian.rank_eq_card_non_zero_eigs] at hr
  exact centeredSum_pos _ h.eigenvalues_nonneg
    (fun e => hne (h.isHermitian.eigenvalues_eq_zero_iff.mp e)) hr

/-- The third central moment of the eigenvalues is positive below half rank. -/
theorem third_central_moment_pos {A : Matrix I I ℂ} (h : A.PosSemidef) (hne : A ≠ 0)
    (hr : 2 * A.rank < Fintype.card I) :
    0 < centeredSum h.isHermitian.eigenvalues / (Fintype.card I : ℝ) := by
  have hn : 0 < Fintype.card I := lt_of_le_of_lt (Nat.zero_le _) hr
  exact div_pos (eigenvalue_sum_pos h hne hr) (by exact_mod_cast hn)

/-- The trace of the cube of the centered matrix is a strictly positive real number. -/
theorem centered_trace_pos {A : Matrix I I ℂ} (h : A.PosSemidef) (hne : A ≠ 0)
    (hr : 2 * A.rank < Fintype.card I) :
    0 < (trace (centered A ^ 3)).re ∧ (trace (centered A ^ 3)).im = 0 := by
  rw [centered_trace_eq_sum h.isHermitian, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨eigenvalue_sum_pos h hne hr, rfl⟩

end

end RecognitionPhysics.Exchange.SpectralMoment
