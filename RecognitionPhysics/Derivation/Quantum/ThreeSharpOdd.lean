import RecognitionPhysics.Derivation.Quantum.ThreeSharpBarrier

/-!
# The three-decision obstruction in all finite dimensions above two

The distance projection is the same in both parities. In odd dimension
the second reflection has one fixed coordinate. It changes the two
ranks and removes one edge from the squared difference estimate. The
normalized shortfall is then at most 12 / ((n - 1) (n + 1)²).
-/

namespace RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpRate SharpDephasing ErasedDecision Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace OddCycle

variable {n m : ℕ} [NeZero n]

private def radius (i : ZMod n) : ℕ := min i.val (n - i.val)

private theorem radius_neg (i : ZMod n) : radius (-i) = radius i := by
  by_cases h : i = 0
  · rw [h, neg_zero]
  letI : NeZero i := ⟨h⟩
  rw [radius, radius, ZMod.val_neg_of_ne_zero]
  have hi := i.val_lt
  omega

private theorem slope (hn : 3 ≤ n) (i : ZMod n) :
    ((radius i : ℝ) - radius (1 - i)) ^ 2 ≤ 1 := by
  have e : radius i ≤ radius (1 - i) + 1 ∧ radius (1 - i) ≤ radius i + 1 := by
    rw [sub_eq_neg_add, ← radius_neg i]
    have hi := (-i).val_lt
    simp only [radius, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : (-i).val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      omega
    rw [show (-i).val + 1 = n by omega, Nat.mod_self]
    omega
  have h₁ : (radius i : ℝ) ≤ radius (1 - i) + 1 := by exact_mod_cast e.1
  have h₂ : (radius (1 - i) : ℝ) ≤ radius i + 1 := by exact_mod_cast e.2
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private def mass (n : ℕ) [NeZero n] : ℝ := ∑ i : ZMod n, (radius i : ℝ) ^ 2

private theorem square_sum (k : ℕ) :
    6 * (∑ i ∈ Finset.range k, ((i : ℝ) + 1) ^ 2) =
      k * (k + 1 : ℝ) * (2 * k + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem mass_exact (h : n = 2 * m + 1) :
    12 * mass n = (n : ℝ) * (n - 1 : ℝ) * (n + 1 : ℝ) := by
  let f (k : ℕ) := (radius (k : ZMod n) : ℝ) ^ 2
  have hh : ∑ k ∈ Finset.range n, f k = mass n := by
    unfold mass
    apply Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod n))
    · simp
    · intro i hi j hj he
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val he
    · intro i _
      exact ⟨i.val, Finset.mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩
    · intros
      rfl
  have hs : ∑ k ∈ Finset.range (m + 1), f k =
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 := by
    have hf : f 0 = 0 := by simp [f, radius]
    rw [Finset.sum_range_succ', hf, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hr : radius ((↑(k + 1 : ℕ)) : ZMod n) = k + 1 := by
      rw [radius, ZMod.val_natCast_of_lt (by omega)]
      omega
    unfold f; rw [hr, Nat.cast_succ]
  have ht : ∑ k ∈ Finset.range m, f (m + 1 + k) =
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun k => ((k : ℝ) + 1) ^ 2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hr : radius ((↑(m + 1 + k : ℕ)) : ZMod n) = m - 1 - k + 1 := by
      rw [radius, ZMod.val_natCast_of_lt (by omega)]
      omega
    simp only [f, hr, Nat.cast_succ]
  have hb : ∑ i ∈ Finset.range n, f i =
      ∑ i ∈ Finset.range (m + 1), f i + ∑ i ∈ Finset.range m, f (m + 1 + i) := by
    exact (congrArg (fun a => ∑ i ∈ Finset.range a, f i)
      (show n = (m + 1) + m by omega)).trans (Finset.sum_range_add f (m + 1) m)
  have hn : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast h
  rw [← hh, hb, hs, ht, hn]
  linarith only [square_sum m]

private theorem mass_pos (h : n = 2 * m + 1) (hn : 3 ≤ n) : 0 < mass n := by
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hu := mass_exact h
  have hv : 0 < (n : ℝ) * (n - 1 : ℝ) * (n + 1 : ℝ) := by
    have ht : 0 < (n : ℝ) - 1 := by linarith
    positivity
  linarith only [hu, hv]

private def axis (i : ZMod n) : ℂ := radius i

private theorem axis_dot :
    star (axis (n := n)) ⬝ᵥ axis = (mass n : ℂ) := by
  simp [dotProduct, axis, mass, pow_two]

/-- The odd case uses the original projection with the same entries. -/
private theorem projection_eq :
    distanceProjection n = (mass n : ℂ)⁻¹ • vecMulVec axis (star axis) := rfl
private theorem axis_hermitian : (distanceProjection n).IsHermitian := by
  simp [IsHermitian, projection_eq, conjTranspose_smul]

private theorem axis_projection (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    distanceProjection n * distanceProjection n = distanceProjection n := by
  have hz : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos h hn).ne'
  simp only [projection_eq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    axis_dot, Matrix.vecMulVec_smul, smul_smul, inv_mul_cancel₀ hz, mul_one]

private theorem axis_trace (h : n = 2 * m + 1) (hn : 3 ≤ n) : (distanceProjection n).trace = 1 := by
  have hz : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos h hn).ne'
  rw [projection_eq, trace_smul, trace_vecMulVec, dotProduct_comm, axis_dot,
    smul_eq_mul, inv_mul_cancel₀ hz]

omit [NeZero n] in
private theorem axis_zero : axis (0 : ZMod n) = 0 := by simp [axis, radius]

private theorem axis_nontrivial (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    distanceProjection n ≠ 0 ∧ distanceProjection n ≠ 1 := by
  constructor
  · intro he
    simpa [he] using axis_trace h hn
  · intro he
    have ht := congrArg (fun X : Matrix (ZMod n) (ZMod n) ℂ => X 0 0) he
    simp [projection_eq, vecMulVec, axis_zero] at ht

private theorem axis_commutes_reflection :
    distanceProjection n * reflection 0 = reflection 0 * distanceProjection n := by
  ext i j
  rw [mul_reflection, reflection_mul]
  simp [projection_eq, vecMulVec, axis, radius_neg]

private theorem axis_commutes_marker :
    distanceProjection n * marker n = marker n * distanceProjection n := by
  ext i j
  rw [marker, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [hi, hj, projection_eq, vecMulVec, axis_zero]

private theorem fixed_iff (h : n = 2 * m + 1) (hn : 3 ≤ n) (i : ZMod n) :
    i + i = 1 ↔ i = (↑(m + 1 : ℕ) : ZMod n) := by
  constructor
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    have hi := i.val_lt
    have hval : i.val = m + 1 := by
      by_cases hl : i.val + i.val < n
      · rw [Nat.mod_eq_of_lt hl] at hv
        omega
      rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + i.val), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    rw [← hval, ZMod.natCast_zmod_val]
  · rintro rfl
    rw [← Nat.cast_add, show m + 1 + (m + 1) = n + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, Nat.cast_one, zero_add]

private theorem reflection_trace (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    (reflection (1 : ZMod n)).trace = 1 := by
  simp [Matrix.trace, reflection, fixed_iff h hn]

private theorem slope_sum (hnm : n = 2 * m + 1) (hn : 3 ≤ n) :
    2 * (∑ i : ZMod n, ((radius i : ℝ) - radius (1 - i)) * radius i) ≤ (n : ℝ) - 1 := by
  let k : ZMod n := ↑(m + 1 : ℕ)
  have he : 1 - k = k := sub_eq_of_eq_add ((fixed_iff hnm hn k).mpr rfl).symm
  have h₀ (i : ZMod n) :
      ((radius i : ℝ) - radius (1 - i)) ^ 2 ≤ 1 - if i = k then 1 else 0 := by
    by_cases hi : i = k
    · simp [hi, he]
    · simpa [hi] using slope hn i
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₀ i
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h

  have e : ∑ i : ZMod n, (radius (1 - i) : ℝ) ^ 2 = ∑ i : ZMod n, (radius i : ℝ) ^ 2 :=
    Equiv.sum_comp (Equiv.subLeft (1 : ZMod n)) (fun i => (radius i : ℝ) ^ 2)
  simp only [sub_sq, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, e,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h ⊢
  simp only [mul_assoc, ← Finset.mul_sum, ← sq] at h ⊢
  rw [show (∑ i : ZMod n, (radius (1 - i) : ℝ) * radius i) =
      ∑ i : ZMod n, (radius i : ℝ) * radius (1 - i) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  linarith only [h]

private theorem leakage (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    (negativeProjection (reflection 1) * distanceProjection n).trace.re ≤
      3 / ((n : ℝ) * (n + 1 : ℝ)) := by
  have h₁ : 0 < (n : ℝ) := by positivity
  have hp := mass_pos h hn
  have e : (negativeProjection (reflection 1) * distanceProjection n).trace.re =
      (2 * mass n)⁻¹ * ∑ i : ZMod n, ((radius i : ℝ) - radius (1 - i)) * radius i := by
    rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, negativeProjection, Matrix.smul_mul, Matrix.sub_mul, one_mul,
      Matrix.smul_apply, Matrix.sub_apply, reflection_mul]
    simp [projection_eq, vecMulVec, axis]
    ring
  rw [e, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_right (slope_sum h hn)
    (show (0 : ℝ) ≤ n * (n + 1 : ℝ) by positivity)
  linarith only [ha, mass_exact h]

private theorem block_positive {P Q : Matrix (ZMod n) (ZMod n) ℂ}
    (hp : P.IsHermitian) (hq : Q.IsHermitian) (h₂ : Q * Q = Q) :
    0 ≤ (Q * P * Q * P).trace.re := by
  have he := energy_nonneg (Q * P * Q)
  rw [energy, conjTranspose_mul, conjTranspose_mul, hp.eq, hq.eq] at he
  have hr : Q * (P * Q) * (Q * P * Q) = Q * P * Q * P * Q := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Q * P) Q Q, h₂]
  rw [hr, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h₂] at he
  exact he

private theorem self_score {P Q : Matrix (ZMod n) (ZMod n) ℂ}
    (hp : P.IsHermitian) (hq : Q.IsHermitian) (h₂ : Q * Q = Q) :
    Q.trace.re - 2 * (Q * P).trace.re ≤ (Q * krausReport (dephase P) Q).trace.re := by
  have he : Q * krausReport (dephase P) Q =
      Q * P * Q * P + (Q - Q * P - (Q * P * Q - Q * P * Q * P)) := by
    rw [dephase_report hp]
    have h : (1 - P) * Q * (1 - P) = Q - Q * P - (P * Q - P * Q * P) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]
      abel
    rw [h]
    simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, h₂]
  have ht : (Q * P * Q).trace = (Q * P).trace := by rw [trace_mul_cycle, h₂]
  rw [he]
  simp only [trace_add, trace_sub, ht, Complex.add_re, Complex.sub_re]
  linarith only [block_positive hp hq h₂]

private theorem complement_score {P Q D : Matrix (ZMod n) (ZMod n) ℂ}
    (hp : P.IsHermitian) (h₁ : P * P = P) (hd : D + Q = 1) :
    D.trace - (D * krausReport (dephase P) D).trace =
      Q.trace - (Q * krausReport (dephase P) Q).trace := by
  have he : krausReport (dephase P) D + krausReport (dephase P) Q = 1 := by
    rw [dephase_report hp, dephase_report hp]
    rw [add_add_add_comm, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul,
      ← Matrix.mul_add, hd, Matrix.mul_one, Matrix.mul_one, h₁, complement_square h₁]
    abel
  have hx := congrArg Matrix.trace (congrArg (fun A => D * A) he)
  have hy := congrArg Matrix.trace (congrArg (fun A => A * krausReport (dephase P) Q) hd)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, trace_add,
    krausReport_trace (dephase P) (dephase_preserving hp h₁)] at hx hy
  linear_combination -hx + hy

theorem distance_preserving (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    KrausTracePreserving (distanceChannel n) :=
  dephase_preserving axis_hermitian (axis_projection h hn)

/-- The second reflection has exactly one fixed coordinate in odd dimension. -/
theorem test_ranks (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    (positiveProjection (reflection (1 : ZMod n))).trace = ↑(((n : ℝ) + 1) / 2) ∧
    (negativeProjection (reflection (1 : ZMod n))).trace = ↑(((n : ℝ) - 1) / 2) := by
  constructor <;> simp [positiveProjection, negativeProjection, reflection_trace h hn, ZMod.card] <;> ring

private theorem readout_loss (P D : Matrix (ZMod n) (ZMod n) ℂ) (a b : ℝ)
    (ha : 0 < a) (ht : D.trace = (a : ℂ))
    (hl : D.trace.re - (D * krausReport (dephase P) D).trace.re ≤ b) :
    1 - effectProbability (dephase P) (projectorState D) D ≤ b / a := by
  rw [ht, Complex.ofReal_re] at hl
  rw [effectProbability, projectorState, ht, krausReport_smul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, inv_mul_eq_div,
    sub_div' ha.ne', div_le_div_iff_of_pos_right ha]
  simpa using hl

private theorem scalar_loss (x y t : ℝ) (ht : 1 < t)
    (hu : 1 - x ≤ (2 * (3 / (t * (t + 1)))) / ((t + 1) / 2))
    (hv : 1 - y ≤ (2 * (3 / (t * (t + 1)))) / ((t - 1) / 2)) :
    1 - (x + y) / 2 ≤ 12 / ((t - 1) * (t + 1) ^ 2) := by
  have h₀ : 0 < t := by linarith
  have hm : 0 < t - 1 := by linarith
  have e : ((2 * (3 / (t * (t + 1)))) / ((t + 1) / 2) +
      (2 * (3 / (t * (t + 1)))) / ((t - 1) / 2)) / 2 =
      12 / ((t - 1) * (t + 1) ^ 2) := by
    field_simp
    ring
  rw [← e]
  linarith only [hu, hv]

private theorem second_readout (h : n = 2 * m + 1) (hn : 3 ≤ n) :
    1 - guessingSuccess (distanceChannel n)
      (projectorState (positiveProjection (reflection 1)))
      (projectorState (negativeProjection (reflection 1)))
      (positiveProjection (reflection 1)) ≤ 12 / (((n : ℝ) - 1) * (n + 1 : ℝ) ^ 2) := by
  let P := distanceProjection n
  let Q := negativeProjection (reflection (1 : ZMod n))
  let D := positiveProjection (reflection (1 : ZMod n))
  have ht : D + Q = 1 := projections_add _
  have he := complement_score (P := P) axis_hermitian (axis_projection h hn) ht
  have hQ₂ : Q * Q = Q := negativeProjection_idempotent (reflection_involution _)
  have hq : Q.IsHermitian := negativeProjection_hermitian (reflection_hermitian _)
  have hb := self_score (P := P) axis_hermitian hq hQ₂
  have hf : 1 - D = Q := by rw [← ht, add_sub_cancel_left]
  have hl : (Q * P).trace.re ≤ 3 / ((n : ℝ) * (n + 1 : ℝ)) := leakage h hn
  have h₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h₂ : 0 < (n : ℝ) - 1 := by linarith only [h₁]
  have hb' : Q.trace.re - (Q * krausReport (dephase P) Q).trace.re ≤
      2 * (3 / ((n : ℝ) * (n + 1 : ℝ))) := by linarith only [hl, hb]
  change 1 - guessingSuccess (dephase P) (projectorState D) (projectorState Q) D ≤ _
  rw [guessingSuccess, hf]
  apply scalar_loss _ _ _ h₁
  · apply readout_loss P D _ _ (by positivity) (test_ranks h hn).1
    rwa [← Complex.sub_re, he, Complex.sub_re]
  · exact readout_loss P Q _ _ (by positivity) (test_ranks h hn).2 hb'

private theorem positive_readout (hn : 3 ≤ n) (j : Fin 3) :
    IsBinaryEffect (positiveProjection (tests n j)) := by
  have hs := sharp_three hn
  have he : 1 - positiveProjection (tests n j) = negativeProjection (tests n j) :=
    sub_eq_of_eq_add (by rw [add_comm, projections_add])
  constructor
  · exact projection_posSemidef (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j))
  · rw [he]
    exact projection_posSemidef (negativeProjection_hermitian (hs.hermitian j))
      (negativeProjection_idempotent (hs.involution j))

private theorem commuting_score (h : n = 2 * m + 1) (hn : 3 ≤ n) (j : Fin 3)
    (hc : distanceProjection n * tests n j = tests n j * distanceProjection n) :
    guessingSuccess (distanceChannel n)
      (projectorState (positiveProjection (tests n j)))
      (projectorState (negativeProjection (tests n j))) (positiveProjection (tests n j)) = 1 := by
  have hs := sharp_three hn
  have hp := positiveProjection_hermitian (hs.hermitian j)
  have hq := negativeProjection_hermitian (hs.hermitian j)
  have h₁ := positiveProjection_idempotent (hs.involution j)
  have h₂ := negativeProjection_idempotent (hs.involution j)
  have hD : 1 - positiveProjection (tests n j) = negativeProjection (tests n j) :=
    sub_eq_of_eq_add (by rw [add_comm, projections_add])
  have hm : distanceProjection n * projectorState (positiveProjection (tests n j)) =
      projectorState (positiveProjection (tests n j)) * distanceProjection n := by
    simp only [projectorState, positiveProjection, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, hc]
  have ht : distanceProjection n * projectorState (negativeProjection (tests n j)) =
      projectorState (negativeProjection (tests n j)) * distanceProjection n := by
    simp only [projectorState, negativeProjection, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, hc]
  rw [guessingSuccess, hD, effectProbability, effectProbability, distanceChannel,
    dephase_fixes axis_hermitian (axis_projection h hn) hm,
    dephase_fixes axis_hermitian (axis_projection h hn) ht]
  have hu := projectorState_trace hp h₁ (hs.positive j)
  have hv := projectorState_trace hq h₂ (hs.negative j)
  simp only [projectorState, Matrix.mul_smul, h₁, h₂] at hu hv ⊢
  rw [hu, hv]
  norm_num

private theorem score_exists (n : ℕ) [NeZero n] :
    ∃ s : Fin 3 → ℝ, distanceScores n s := by
  choose F hf hm using fun j : Fin 3 => exists_maximizing_effect (distanceChannel n)
    (projectorState (positiveProjection (tests n j)))
    (projectorState (negativeProjection (tests n j)))
  refine ⟨fun j => guessingSuccess (distanceChannel n)
    (projectorState (positiveProjection (tests n j)))
    (projectorState (negativeProjection (tests n j))) (F j), ?_⟩
  intro j
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rintro y ⟨G, _, hg, rfl⟩
    rw [orientedScore_eq, abs_one, one_mul]
    exact hm j G hg
  · intro x hx
    apply hx
    exact ⟨F j, Set.mem_univ _, hf j, by rw [orientedScore_eq, abs_one, one_mul]⟩

private theorem score_bounds (h : n = 2 * m + 1) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) (j : Fin 3) :
    guessingSuccess (distanceChannel n)
      (projectorState (positiveProjection (tests n j)))
      (projectorState (negativeProjection (tests n j))) (positiveProjection (tests n j))
      ≤ s j ∧ s j ≤ 1 := by
  constructor
  · apply (hd j).2.1
    exact ⟨_, Set.mem_univ _, positive_readout hn j,
      by rw [orientedScore_eq, abs_one, one_mul]⟩
  have hs := sharp_three hn
  have hp := positiveProjection_hermitian (hs.hermitian j)
  have hq := negativeProjection_hermitian (hs.hermitian j)
  have h₁ := positiveProjection_idempotent (hs.involution j)
  have h₂ := negativeProjection_idempotent (hs.involution j)
  have hρ : IsDensity (projectorState (positiveProjection (tests n j))) :=
    ⟨projectorState_posSemidef hp h₁, projectorState_trace hp h₁ (hs.positive j)⟩
  have hσ : IsDensity (projectorState (negativeProjection (tests n j))) :=
    ⟨projectorState_posSemidef hq h₂, projectorState_trace hq h₂ (hs.negative j)⟩
  apply (hd j).2.2
  rintro x ⟨G, _, hg, rfl⟩
  rw [orientedScore_eq, abs_one, one_mul]
  exact (guessingSuccess_bounds _ (distance_preserving h hn) hρ hσ hg).2

/-- The marker and the first reflection retain perfect scores. On the
second reflection the success shortfall is at most 12 / ((n - 1) (n + 1)²). -/
theorem distance_scores (h : n = 2 * m + 1) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) :
    s 0 = 1 ∧ s 2 = 1 ∧ 0 ≤ 1 - s 1 ∧ 1 - s 1 ≤ 12 / (((n : ℝ) - 1) * ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨h₀, h₀'⟩ := score_bounds h hn hd 0
  obtain ⟨h₁, h₁'⟩ := score_bounds h hn hd 1
  obtain ⟨h₂, h₂'⟩ := score_bounds h hn hd 2
  rw [commuting_score h hn 0 axis_commutes_reflection] at h₀
  rw [commuting_score h hn 2 axis_commutes_marker] at h₂
  exact ⟨le_antisymm h₀' h₀, le_antisymm h₂' h₂, sub_nonneg.mpr h₁',
    (sub_le_sub_left h₁ 1).trans (second_readout h hn)⟩

theorem distance_losses (h : n = 2 * m + 1) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) :
    (∑ j, (1 - s j)) ≤ 12 / (((n : ℝ) - 1) * ((n : ℝ) + 1) ^ 2) ∧
    deficit (tests n) (fun _ => 1) s ≤ 6 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) := by
  obtain ⟨h₀, h₂, _, hb⟩ := distance_scores h hn hd
  have hw : weight (tests n 1) = ((n : ℝ) + 1) / 2 := by
    change weight (reflection (1 : ZMod n)) = _
    simp only [weight, (test_ranks h hn).1, (test_ranks h hn).2, Complex.ofReal_re]
    exact max_eq_left (by linarith)
  constructor
  · simpa only [Fin.sum_univ_three, h₀, h₂, sub_self, zero_add, add_zero] using hb
  · simp only [deficit, Fin.sum_univ_three, h₀, h₂, abs_one, div_one, sub_self,
      mul_zero, zero_add, add_zero, hw]
    refine (mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ ((n : ℝ) + 1) / 2)).trans_eq ?_
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hp : 0 < (n : ℝ) - 1 := by linarith
    field_simp
    ring

private def liftOne (X : Matrix (ZMod n) (ZMod n) ℂ) :=
  X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)

private theorem lift_density {X : Matrix (ZMod n) (ZMod n) ℂ} (hx : Pure X) :
    IsDensity (liftOne X) := by
  refine ⟨hx.positive.kronecker PosSemidef.one, ?_⟩
  simp [liftOne, trace_kronecker, hx.trace_one]

private theorem lift_effect {X : Matrix (ZMod n) (ZMod n) ℂ} (hx : IsBinaryEffect X) :
    IsBinaryEffect (liftOne X) := by
  refine ⟨hx.1.kronecker PosSemidef.one, ?_⟩
  have hm : 1 - liftOne X = liftOne (1 - X) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have e : r = s := Subsingleton.elim _ _
    subst s
    simp [liftOne, Matrix.one_apply]
  rw [hm]
  exact hx.2.kronecker PosSemidef.one

private theorem lift_trace (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    (liftOne X * liftOne Y).trace = (X * Y).trace := by
  rw [liftOne, liftOne, ← mul_kronecker_mul, trace_kronecker]
  simp

private theorem lift_equal (K : Bool → Matrix (ZMod n) (ZMod n) ℂ)
    {X Y : Matrix (ZMod n) (ZMod n) ℂ} (he : krausReport K X = krausReport K Y) :
    krausReport (referenceKraus K 1) (liftOne X) =
      krausReport (referenceKraus K 1) (liftOne Y) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  have e : r = s := Subsingleton.elim _ _
  subst s
  have h (D : Matrix (ZMod n) (ZMod n) ℂ) :
      krausReport (referenceKraus K 1) (liftOne D) (i,r) (j,r) = krausReport K D i j := by
    have h' := congrFun (congrFun (reference_slice K 1 (liftOne D) r r) i) j
    simpa [liftOne] using h'
  rw [h, h, he]

/-- The output identifies two orthogonal pure inputs. An event that
distinguishes them gives error at least one half for every decoder. -/
theorem distance_error (h : n = 2 * m + 1) (hn : 3 ≤ n)
    {B : Type} [Fintype B] [DecidableEq B]
    (R : B → Matrix (ZMod n) (ZMod n) ℂ) {t : ℝ}
    (hr : Recovers (distanceChannel n) R t) : 1 / 2 ≤ t := by
  obtain ⟨hz, ho⟩ := axis_nontrivial h hn
  obtain ⟨X, Y, hx, hy, hxy, he⟩ := erased_pair axis_hermitian (axis_projection h hn) hz ho
  obtain ⟨hp, hq, h₁, h₂⟩ := best_decision hx hxy
  have hf : IsBinaryEffect (liftOne X) := lift_effect ⟨hp, hq⟩
  have hv := hr.2 1 _ (lift_density hx) _ hf
  have hw := hr.2 1 _ (lift_density hy) _ hf
  rw [lift_equal (distanceChannel n) he, lift_trace, h₁, Complex.one_re] at hv
  rw [lift_trace, h₂, Complex.zero_re] at hw
  linarith only [(abs_le.mp hv).1, (abs_le.mp hw).2]

end OddCycle

variable {n : ℕ} [NeZero n]

theorem distance_preserving_all (hn : 3 ≤ n) :
    KrausTracePreserving (distanceChannel n) := by
  rcases Nat.even_or_odd n with ⟨m, h⟩ | ⟨m, h⟩
  · exact distance_preserving (h.trans (two_mul m).symm)
  · exact OddCycle.distance_preserving h hn

theorem distance_losses_all (hn : 3 ≤ n) {s : Fin 3 → ℝ} (hd : distanceScores n s) :
    (∑ j, (1 - s j)) ≤ 16 / (n : ℝ) ^ 3 ∧
    deficit (tests n) (fun _ => 1) s ≤ 8 / (n : ℝ) ^ 2 := by
  rcases Nat.even_or_odd n with ⟨m, h⟩ | ⟨m, h⟩
  · exact distance_losses (h.trans (two_mul m).symm) hn hd
  obtain ⟨hl, hw⟩ := OddCycle.distance_losses h hn hd
  have ht : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 1 := by linarith
  have hn' : 0 < (n : ℝ) := by linarith
  have hs : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [ht]
  constructor
  · apply hl.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (0 : ℝ) ≤ n ^ 3 by positivity,
      mul_nonneg (sub_nonneg.mpr ht) hn'.le, ht]
  · apply hw.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]

theorem distance_error_all (hn : 3 ≤ n) {B : Type} [Fintype B] [DecidableEq B]
    (R : B → Matrix (ZMod n) (ZMod n) ℂ) {t : ℝ}
    (hr : Recovers (distanceChannel n) R t) : 1 / 2 ≤ t := by
  rcases Nat.even_or_odd n with ⟨m, h⟩ | ⟨m, h⟩
  · exact distance_error (h.trans (two_mul m).symm) R hr
  · exact OddCycle.distance_error h hn R hr

/-- In every dimension at least three there is a trace-preserving
channel with a fixed obstruction to recovery despite these small losses.
The scores are suprema over all binary effects. -/
theorem three_barrier_all (hn : 3 ≤ n) :
    KrausTracePreserving (distanceChannel n) ∧
    ∃ s : Fin 3 → ℝ, distanceScores n s ∧
      (∑ j, (1 - s j)) ≤ 16 / (n : ℝ) ^ 3 ∧
      deficit (tests n) (fun _ => 1) s ≤ 8 / (n : ℝ) ^ 2 ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (R : B → Matrix (ZMod n) (ZMod n) ℂ),
        ∀ t : ℝ, Recovers (distanceChannel n) R t → 1 / 2 ≤ t := by
  obtain ⟨s, hd⟩ := OddCycle.score_exists n
  obtain ⟨hs, hw⟩ := distance_losses_all hn hd
  exact ⟨distance_preserving_all hn, s, hd, hs, hw,
    fun _ _ _ R _ hr => distance_error_all hn R hr⟩

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Even for this one channel, a nonnegative multiplier of the sum
of the shortfalls must be at least n³/32. -/
theorem three_coefficient_lower_all (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) {b : ℝ} (hb : 0 ≤ b)
    (R : B → Matrix (ZMod n) (ZMod n) ℂ)
    (hr : Recovers (distanceChannel n) R (b * ∑ j, (1 - s j))) :
    (n : ℝ) ^ 3 / 32 ≤ b := by
  have e := (distance_error_all hn R hr).trans
    (mul_le_mul_of_nonneg_left (distance_losses_all hn hd).1 hb)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at e
  linarith only [e]

/-- With rank weighting the required multiplier is at least n²/16. -/
theorem three_weighted_coefficient_lower_all (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) {b : ℝ} (hb : 0 ≤ b)
    (R : B → Matrix (ZMod n) (ZMod n) ℂ)
    (hr : Recovers (distanceChannel n) R (b * deficit (tests n) (fun _ => 1) s)) :
    (n : ℝ) ^ 2 / 16 ≤ b := by
  have e := (distance_error_all hn R hr).trans
    (mul_le_mul_of_nonneg_left (distance_losses_all hn hd).2 hb)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at e
  linarith only [e]

end
end RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions
