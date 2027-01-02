import RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions
import RecognitionPhysics.Derivation.Quantum.SharpRate

/-!
# A recovery bound for two reflections and one marker

The two reflection tests control the variation of each cyclic diagonal.
Following both arcs from its first entry bounds the cost of the path.
The marker controls that first entry except on the main diagonal, where
we first subtract a scalar matrix.
-/

namespace RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion SharpRate Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem sum_cycle (f : ZMod n → ℝ) :
    ∑ k ∈ Finset.range n, f k = ∑ k, f k := by
  apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod n))
  · simp
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val he
  · intro i _
    exact ⟨i.val, Finset.mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩
  · intros
    rfl

/-- Each of the two arcs bounds the increase from the first entry. -/
private theorem cycle_bound (f : ZMod n → ℂ) (i : ZMod n) :
    2 * (‖f i‖ - ‖f 0‖) ≤ ∑ k, ‖f (k + 1) - f k‖ := by
  let g (k : ℕ) := ‖f k‖
  let r (k : ℕ) := ‖f (k + 1) - f k‖
  have hp : g i.val - g 0 ≤ ∑ k ∈ Finset.range i.val, r k := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [g, r] using norm_sub_norm_le (f ((k : ZMod n) + 1)) (f k)
  have hs : ∑ k ∈ Finset.Ico i.val n, (g k - g (k + 1)) = g i.val - g n := by
    have h := Finset.sum_range_add_sum_Ico (fun k => g k - g (k + 1)) i.val_lt.le
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at h
    linarith
  have hq : g i.val - g n ≤ ∑ k ∈ Finset.Ico i.val n, r k := by
    rw [← hs]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [g, r, norm_sub_rev (f k) (f ((k : ZMod n) + 1))] using
      norm_sub_norm_le (f k) (f ((k : ZMod n) + 1))
  have hh := add_le_add hp hq
  rw [Finset.sum_range_add_sum_Ico r i.val_lt.le] at hh
  rw [← sum_cycle (fun k => ‖f (k + 1) - f k‖), two_mul]
  simpa [g, r] using hh

private theorem cost_bound (c : ℝ) (u v : ZMod n → ℝ) :
    (c + ∑ k, (u k + v k)) ^ 2 ≤ ((n : ℝ) + n + 1) *
      (c ^ 2 + ∑ k, (u k ^ 2 + v k ^ 2)) := by
  let f : Option (ZMod n ⊕ ZMod n) → ℝ :=
    fun i => i.elim c (Sum.elim u v)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f
  simpa [f, Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib,
    ZMod.card] using h

private theorem energy_entries (X : Matrix (ZMod n) (ZMod n) ℂ) :
    energy X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [energy, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.sq_norm]

private def delta (S X : Matrix (ZMod n) (ZMod n) ℂ) :=
  positiveProjection S * X - X * positiveProjection S

private theorem delta_entry (S X : Matrix (ZMod n) (ZMod n) ℂ) (i j : ZMod n) :
    delta S X i j = (2 : ℂ)⁻¹ * ((S * X) i j - (X * S) i j) := by
  simp only [delta, positiveProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private theorem marker_entry (X : Matrix (ZMod n) (ZMod n) ℂ) (j : ZMod n) :
    delta (marker n) X 0 j = (X - X 0 0 • (1 : Matrix (ZMod n) (ZMod n) ℂ)) 0 j := by
  rw [delta_entry, marker, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, Ne.symm hj]
    ring

private theorem step_bound (X : Matrix (ZMod n) (ZMod n) ℂ) (k j : ZMod n) :
    ‖X (k + 1) (k + 1 + j) - X k (k + j)‖ ≤
      2 * (‖delta (reflection 0) X (-k) (k + j)‖ +
           ‖delta (reflection 1) X (-k) (k + 1 + j)‖) := by
  have h : X (k + 1) (k + 1 + j) - X k (k + j) =
      2 * (delta (reflection 1) X (-k) (k + 1 + j) -
        delta (reflection 0) X (-k) (k + j)) := by
    simp only [delta_entry, reflection_mul, mul_reflection,
      show 1 - -k = k + 1 by abel, show 1 - (k + 1 + j) = 0 - (k + j) by abel,
      sub_neg_eq_add, zero_add]
    ring
  rw [h, norm_mul, Complex.norm_ofNat, add_comm ‖delta (reflection 0) X (-k) (k + j)‖]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)

private theorem entry_bound (X : Matrix (ZMod n) (ZMod n) ℂ) (hx : X 0 0 = 0)
    (i j : ZMod n) :
    ‖X i (i + j)‖ ^ 2 ≤ ((n : ℝ) + n + 1) * (‖delta (marker n) X 0 j‖ ^ 2 +
      ∑ k, (‖delta (reflection 0) X (-k) (k + j)‖ ^ 2 +
        ‖delta (reflection 1) X (-k) (k + 1 + j)‖ ^ 2)) := by
  apply le_trans _ (cost_bound ‖delta (marker n) X 0 j‖
    (fun k => ‖delta (reflection 0) X (-k) (k + j)‖)
    (fun k => ‖delta (reflection 1) X (-k) (k + 1 + j)‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := (cycle_bound (fun k => X k (k + j)) i).trans
    (Finset.sum_le_sum fun k _ => step_bound X k j)
  rw [← Finset.mul_sum, zero_add] at h
  rw [marker_entry, hx, zero_smul, sub_zero]
  linarith only [h]

private theorem off_sum (Y : Matrix (ZMod n) (ZMod n) ℂ) (b : ZMod n → ZMod n) :
    ∑ j, ∑ k, ‖Y (-k) (b k + j)‖ ^ 2 = energy Y := by
  rw [Finset.sum_comm, energy_entries]
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
    (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun i => ∑ j, ‖Y i j‖ ^ 2))
  exact Equiv.sum_comp (Equiv.addLeft (b k)) (fun j => ‖Y (-k) j‖ ^ 2)

private theorem first_row (Y : Matrix (ZMod n) (ZMod n) ℂ) :
    ∑ j, ‖Y 0 j‖ ^ 2 ≤ energy Y := by
  rw [energy_entries]
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖Y i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private theorem anchored_bound (X : Matrix (ZMod n) (ZMod n) ℂ) (hx : X 0 0 = 0) :
    energy X ≤ (n : ℝ) * (n + n + 1 : ℝ) * penalty (tests n) X := by
  have h (i : ZMod n) : ∑ j, ‖X i j‖ ^ 2 ≤
      ((n : ℝ) + n + 1) * penalty (tests n) X := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => ‖X i j‖ ^ 2)]
    refine (Finset.sum_le_sum (fun j _ => entry_bound X hx i j)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Finset.sum_add_distrib]
    rw [off_sum _ (fun k => k), off_sum _ (fun k => k + 1)]
    rw [penalty, Fin.sum_univ_three]
    change _ ≤ energy (delta (reflection 0) X) + energy (delta (reflection 1) X) +
      energy (delta (marker n) X)
    linarith only [first_row (delta (marker n) X)]
  rw [energy_entries]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_assoc, le_refl]

private theorem shift_delta (S X : Matrix (ZMod n) (ZMod n) ℂ) (c : ℂ) :
    delta S (X - c • (1 : Matrix (ZMod n) (ZMod n) ℂ)) = delta S X := by
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul]
  abel

private theorem shift_energy (X : Matrix (ZMod n) (ZMod n) ℂ) (hx : X.trace = 0) (c : ℂ) :
    energy X ≤ energy (X - c • (1 : Matrix (ZMod n) (ZMod n) ℂ)) := by
  let Y := c • (1 : Matrix (ZMod n) (ZMod n) ℂ)
  have h₁ : (Xᴴ * Y).trace = 0 := by simp [Y, trace_conjTranspose, hx]
  have h₂ : (Yᴴ * X).trace = 0 := by simp [Y, hx]
  change energy X ≤ energy (X - Y)
  simp only [energy, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, h₁, h₂,
    sub_zero, zero_sub, sub_neg_eq_add, Complex.add_re]
  exact le_add_of_nonneg_right (energy_nonneg Y)

/-- The spectral gap for these three tests is at least 1 / (n (2n + 1)).
This estimate also applies to matrices without a Hermiticity assumption. -/
theorem three_gap : Gap (tests n) (1 / ((n : ℝ) * (2 * n + 1))) := by
  intro X ht
  let Y := X - X 0 0 • (1 : Matrix (ZMod n) (ZMod n) ℂ)
  have hY : Y 0 0 = 0 := by simp [Y]
  have he : penalty (tests n) Y = penalty (tests n) X := by
    exact Finset.sum_congr rfl fun j _ => congrArg energy (shift_delta (tests n j) X (X 0 0))
  have h := (shift_energy X ht (X 0 0)).trans (anchored_bound Y hY)
  rw [he, ← two_mul] at h
  have hn : 0 < n := NeZero.pos n
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm (penalty _ _)]
  exact h

theorem sharp_three (hn : 3 ≤ n) : Sharp (tests n) :=
  ⟨tests_hermitian, tests_involution, fun j => (tests_nonzero hn j).1,
    fun j => (tests_nonzero hn j).2⟩

variable {O A : Type} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]

/-- One decoder for all calibrations, all scores and every finite reference. -/
theorem three_weighted_rate (hn : 3 ≤ n)
    (K : A → Matrix O (ZMod n) ℂ) (hk : KrausTracePreserving K) :
    ∃ R : A ⊕ O → Matrix (ZMod n) O ℂ, KrausTracePreserving R ∧
      ∀ (available : Fin 3 → Set (Matrix O O ℂ)) (a c s : Fin 3 → ℝ),
        ScoreData K (tests n) available a c s →
          Recovers K R (4 * n * (2 * n + 1 : ℝ) * deficit (tests n) c s) := by
  obtain ⟨R, hr, h⟩ := universal_decoder K hk
  refine ⟨R, hr, fun available a c s hd => ?_⟩
  have h' := h (tests n) (sharp_three hn) _ (by positivity) three_gap available a c s hd
  rw [div_div_eq_mul_div, div_one] at h'
  convert h' using 1
  ring

omit [DecidableEq A] in
theorem deficit_bound (hn : 3 ≤ n) (K : A → Matrix O (ZMod n) ℂ)
    (hk : KrausTracePreserving K) {available : Fin 3 → Set (Matrix O O ℂ)}
    {a c s : Fin 3 → ℝ} (hd : ScoreData K (tests n) available a c s) :
    deficit (tests n) c s ≤ n * ∑ j, (1 - s j / |c j|) := by
  rw [deficit, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hs := sharp_three hn
  have hp := positiveProjection_hermitian (hs.hermitian j)
  have hq := negativeProjection_hermitian (hs.hermitian j)
  have h₁ := positiveProjection_idempotent (hs.involution j)
  have h₂ := negativeProjection_idempotent (hs.involution j)
  have hu : s j ≤ |c j| := by
    have hρ : IsDensity (projectorState (positiveProjection (tests n j))) :=
      ⟨projectorState_posSemidef hp h₁, projectorState_trace hp h₁ (hs.positive j)⟩
    have hσ : IsDensity (projectorState (negativeProjection (tests n j))) :=
      ⟨projectorState_posSemidef hq h₂, projectorState_trace hq h₂ (hs.negative j)⟩
    apply (hd j).2.2
    rintro y ⟨F, _, hf, rfl⟩
    rw [orientedScore_eq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (guessingSuccess_bounds K hk hρ hσ hf).2 (abs_nonneg (c j))
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr
    ((div_le_one (abs_pos.mpr (hd j).1)).mpr hu))
  have he := congrArg (fun X => (Matrix.trace X).re) (projections_add (tests n j))
  simp only [trace_add, Complex.add_re, trace_one, Complex.natCast_re, ZMod.card] at he
  exact max_le (by linarith only [he, (Complex.nonneg_iff.mp
    (projection_posSemidef hq h₂).trace_nonneg).1])
    (by linarith only [he, (Complex.nonneg_iff.mp
    (projection_posSemidef hp h₁).trace_nonneg).1])

/-- In terms of the unweighted sum of the three normalized shortfalls,
one channel-dependent decoder suffices with coefficient 4 n² (2n + 1). -/
theorem three_rate (hn : 3 ≤ n)
    (K : A → Matrix O (ZMod n) ℂ) (hk : KrausTracePreserving K) :
    ∃ R : A ⊕ O → Matrix (ZMod n) O ℂ, KrausTracePreserving R ∧
      ∀ (available : Fin 3 → Set (Matrix O O ℂ)) (a c s : Fin 3 → ℝ),
        ScoreData K (tests n) available a c s →
          Recovers K R (4 * (n : ℝ) ^ 2 * (2 * n + 1) *
            ∑ j, (1 - s j / |c j|)) := by
  obtain ⟨R, hr, h⟩ := three_weighted_rate hn K hk
  refine ⟨R, hr, fun available a c s hd => ⟨hr, ?_⟩⟩
  intro d X hx F hf
  refine ((h available a c s hd).2 d X hx F hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (deficit_bound hn K hk hd)
    (show (0 : ℝ) ≤ 4 * n * (2 * n + 1) by positivity)).trans_eq ?_
  ring

end
end RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions
