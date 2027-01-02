import RecognitionPhysics.Derivation.Quantum.ThreeSharpRate
import RecognitionPhysics.Derivation.Quantum.ErasedDecision

/-!
# How the three-test loss can hide a fixed recovery error

Dephase along the vector of distances from zero on an even cycle.
The first reflection and the marker preserve its line. The second
reflection changes each coordinate by at most one. Both eigenspaces
of that reflection have dimension n/2. The resulting three normalized
shortfalls sum to at most 16/n³, yet some event has error at least 1/2
for every decoder.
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

variable {n m : ℕ} [NeZero n]

private def radius (i : ZMod n) : ℕ := min i.val (n - i.val)

private theorem radius_neg (i : ZMod n) : radius (-i) = radius i := by
  by_cases h : i = 0
  · rw [h, neg_zero]
  letI : NeZero i := ⟨h⟩
  rw [radius, radius, ZMod.val_neg_of_ne_zero]
  have hi := i.val_lt
  omega

private theorem antipodal (h : n = 2 * m) (i : ZMod n) :
    radius i + radius (i + (m : ZMod n)) = m := by
  have hi := i.val_lt
  have hm : m < n := by omega
  simp only [radius, ZMod.val_add, ZMod.val_natCast_of_lt hm]
  by_cases ht : i.val + m < n
  · rw [Nat.mod_eq_of_lt ht]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + m), Nat.mod_eq_of_lt (by omega)]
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

private theorem mass_lower (h : n = 2 * m) : (n : ℝ) ^ 3 ≤ 16 * mass n := by
  have h₀ (i : ZMod n) : (n : ℝ) ^ 2 ≤
      8 * ((radius i : ℝ) ^ 2 + (radius (i + (m : ZMod n)) : ℝ) ^ 2) := by
    have he : (n : ℝ) = 2 * ((radius i : ℝ) + radius (i + (m : ZMod n))) := by
      exact_mod_cast h.trans (congrArg (2 * ·) (antipodal h i).symm)
    rw [he]
    nlinarith only [sq_nonneg ((radius i : ℝ) - radius (i + (m : ZMod n)))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₀ i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hs
  have ht : ∑ i : ZMod n, (radius (i + (m : ZMod n)) : ℝ) ^ 2 = mass n :=
    Equiv.sum_comp (Equiv.addRight (m : ZMod n)) (fun i => (radius i : ℝ) ^ 2)
  rw [ht] at hs
  unfold mass at *
  linarith only [hs]

private theorem mass_pos (h : n = 2 * m) : 0 < mass n := by
  have hn : 0 < n := NeZero.pos n
  linarith only [mass_lower h, show (0 : ℝ) < n ^ 3 by positivity]

private def axis (i : ZMod n) : ℂ := radius i

private theorem axis_dot :
    star (axis (n := n)) ⬝ᵥ axis = (mass n : ℂ) := by
  simp [dotProduct, axis, mass, pow_two]

/-- Projection onto the distance vector of the cycle. -/
def distanceProjection (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  (mass n : ℂ)⁻¹ • vecMulVec axis (star axis)

private theorem axis_hermitian : (distanceProjection n).IsHermitian := by
  simp [IsHermitian, distanceProjection, conjTranspose_smul]

private theorem axis_projection (h : n = 2 * m) :
    distanceProjection n * distanceProjection n = distanceProjection n := by
  have hz : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos h).ne'
  simp only [distanceProjection, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    axis_dot, Matrix.vecMulVec_smul, smul_smul, inv_mul_cancel₀ hz, mul_one]

private theorem axis_trace (h : n = 2 * m) : (distanceProjection n).trace = 1 := by
  have hz : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos h).ne'
  rw [distanceProjection, trace_smul, trace_vecMulVec, dotProduct_comm, axis_dot,
    smul_eq_mul, inv_mul_cancel₀ hz]

omit [NeZero n] in
private theorem axis_zero : axis (0 : ZMod n) = 0 := by simp [axis, radius]

private theorem axis_nontrivial (h : n = 2 * m) :
    distanceProjection n ≠ 0 ∧ distanceProjection n ≠ 1 := by
  constructor
  · intro he
    simpa [he] using axis_trace h
  · intro he
    have ht := congrArg (fun X : Matrix (ZMod n) (ZMod n) ℂ => X 0 0) he
    simp [distanceProjection, vecMulVec, axis_zero] at ht

private theorem axis_commutes_reflection :
    distanceProjection n * reflection 0 = reflection 0 * distanceProjection n := by
  ext i j
  rw [mul_reflection, reflection_mul]
  simp [distanceProjection, vecMulVec, axis, radius_neg]

private theorem axis_commutes_marker :
    distanceProjection n * marker n = marker n * distanceProjection n := by
  ext i j
  rw [marker, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [hi, hj, distanceProjection, vecMulVec, axis_zero]

private theorem reflection_rank (h : n = 2 * m) (hn : 3 ≤ n) :
    (reflection (1 : ZMod n)).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : i + i ≠ (1 : ZMod n) := by
    intro e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    have hi := i.val_lt
    by_cases hl : i.val + i.val < n
    · rw [Nat.mod_eq_of_lt hl] at hv
      omega
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val + i.val), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  simp [reflection, hne]

private theorem slope_sum (hn : 3 ≤ n) :
    2 * (∑ i : ZMod n, ((radius i : ℝ) - radius (1 - i)) * radius i) ≤ (n : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => slope hn i
  have e : ∑ i : ZMod n, (radius (1 - i) : ℝ) ^ 2 = ∑ i : ZMod n, (radius i : ℝ) ^ 2 :=
    Equiv.sum_comp (Equiv.subLeft (1 : ZMod n)) (fun i => (radius i : ℝ) ^ 2)
  simp only [sub_sq, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, e,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h ⊢
  simp only [mul_assoc, ← Finset.mul_sum, ← sq] at h ⊢
  rw [show (∑ i : ZMod n, (radius (1 - i) : ℝ) * radius i) = ∑ i : ZMod n, (radius i : ℝ) * radius (1 - i) from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  linarith only [h]

private theorem leakage (h : n = 2 * m) (hn : 3 ≤ n) :
    (negativeProjection (reflection 1) * distanceProjection n).trace.re ≤
      4 / (n : ℝ) ^ 2 := by
  have h₁ : 0 < (n : ℝ) := by positivity
  have hp := mass_pos h
  have e : (negativeProjection (reflection 1) * distanceProjection n).trace.re =
      (2 * mass n)⁻¹ * ∑ i : ZMod n, ((radius i : ℝ) - radius (1 - i)) * radius i := by
    rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, negativeProjection, Matrix.smul_mul, Matrix.sub_mul, one_mul,
      Matrix.smul_apply, Matrix.sub_apply, reflection_mul]
    simp [distanceProjection, vecMulVec, axis]
    ring
  rw [e, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_right (slope_sum hn) (sq_nonneg (n : ℝ))
  linarith only [ha, mass_lower h]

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
    (hp : P.IsHermitian) (h₁ : P * P = P) (hd : D + Q = 1) (ht : D.trace = Q.trace) :
    (D * krausReport (dephase P) D).trace = (Q * krausReport (dephase P) Q).trace := by
  have he : krausReport (dephase P) D + krausReport (dephase P) Q = 1 := by
    rw [dephase_report hp, dephase_report hp]
    rw [add_add_add_comm, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul,
      ← Matrix.mul_add, hd, Matrix.mul_one, Matrix.mul_one, h₁, complement_square h₁]
    abel
  have hx := congrArg Matrix.trace (congrArg (fun A => D * A) he)
  have hy := congrArg Matrix.trace (congrArg (fun A => A * krausReport (dephase P) Q) hd)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, trace_add, ht,
    krausReport_trace (dephase P) (dephase_preserving hp h₁)] at hx hy
  exact add_right_cancel (hx.trans ((add_comm _ _).trans hy).symm)

/-- Dephasing in the distance direction. -/
def distanceChannel (n : ℕ) [NeZero n] : Bool → Matrix (ZMod n) (ZMod n) ℂ :=
  dephase (distanceProjection n)

theorem distance_preserving (h : n = 2 * m) :
    KrausTracePreserving (distanceChannel n) :=
  dephase_preserving axis_hermitian (axis_projection h)

private theorem half_rank (h : n = 2 * m) (hn : 3 ≤ n) :
    (positiveProjection (reflection (1 : ZMod n))).trace = (n : ℂ) / 2 ∧
    (negativeProjection (reflection (1 : ZMod n))).trace = (n : ℂ) / 2 := by
  simp [positiveProjection, negativeProjection, reflection_rank h hn, ZMod.card]
  ring

private theorem second_readout (h : n = 2 * m) (hn : 3 ≤ n) :
    1 - guessingSuccess (distanceChannel n)
      (projectorState (positiveProjection (reflection 1)))
      (projectorState (negativeProjection (reflection 1)))
      (positiveProjection (reflection 1)) ≤ 16 / (n : ℝ) ^ 3 := by
  let P := distanceProjection n
  let Q := negativeProjection (reflection (1 : ZMod n))
  let D := positiveProjection (reflection (1 : ZMod n))
  have ht : D + Q = 1 := projections_add _
  obtain ⟨hD, hQ⟩ := half_rank h hn
  have he := complement_score (P := P) axis_hermitian (axis_projection h) ht (hD.trans hQ.symm)
  have hQ₂ : Q * Q = Q := negativeProjection_idempotent (reflection_involution _)
  have hq : Q.IsHermitian := negativeProjection_hermitian (reflection_hermitian _)
  have hb := self_score (P := P) axis_hermitian hq hQ₂
  have hf : 1 - D = Q := by rw [← ht, add_sub_cancel_left]
  change 1 - guessingSuccess (dephase P) (projectorState D) (projectorState Q) D ≤ _
  change D.trace = _ at hD
  change Q.trace = _ at hQ
  rw [guessingSuccess, hf]
  simp only [effectProbability, projectorState, hD, hQ, krausReport_smul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, he, inv_div]
  have hn' : 0 < (n : ℝ) := by positivity
  have hl : (Q * P).trace.re ≤ 4 / (n : ℝ) ^ 2 := leakage h hn
  rw [hQ, Complex.div_ofNat_re, Complex.natCast_re] at hb
  rw [show (2 : ℂ) / n = ↑((2 : ℝ) / n) by push_cast; rfl]
  simp only [Complex.re_ofReal_mul, add_self_div_two]
  have hlow : (n : ℝ) / 2 - 2 * (4 / (n : ℝ) ^ 2) ≤
      (Q * krausReport (dephase P) Q).trace.re := by linarith only [hl, hb]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ (2 : ℝ) / n by positivity)) 1).trans_eq ?_
  field_simp
  ring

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

private theorem commuting_score (h : n = 2 * m) (hn : 3 ≤ n) (j : Fin 3)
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
    dephase_fixes axis_hermitian (axis_projection h) hm,
    dephase_fixes axis_hermitian (axis_projection h) ht]
  have hu := projectorState_trace hp h₁ (hs.positive j)
  have hv := projectorState_trace hq h₂ (hs.negative j)
  simp only [projectorState, Matrix.mul_smul, h₁, h₂] at hu hv ⊢
  rw [hu, hv]
  norm_num

/-- Full effect availability, zero offsets and unit contrasts. -/
def distanceScores (n : ℕ) [NeZero n] (s : Fin 3 → ℝ) : Prop :=
  ScoreData (distanceChannel n) (tests n) (fun _ => Set.univ)
    (fun _ => 0) (fun _ => 1) s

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

private theorem score_bounds (h : n = 2 * m) (hn : 3 ≤ n)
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
  exact (guessingSuccess_bounds _ (distance_preserving h) hρ hσ hg).2

/-- The marker and the first reflection retain perfect scores. On the
second reflection the success shortfall is at most 16/n³. -/
theorem distance_scores (h : n = 2 * m) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) :
    s 0 = 1 ∧ s 2 = 1 ∧ 0 ≤ 1 - s 1 ∧ 1 - s 1 ≤ 16 / (n : ℝ) ^ 3 := by
  obtain ⟨h₀, h₀'⟩ := score_bounds h hn hd 0
  obtain ⟨h₁, h₁'⟩ := score_bounds h hn hd 1
  obtain ⟨h₂, h₂'⟩ := score_bounds h hn hd 2
  rw [commuting_score h hn 0 axis_commutes_reflection] at h₀
  rw [commuting_score h hn 2 axis_commutes_marker] at h₂
  exact ⟨le_antisymm h₀' h₀, le_antisymm h₂' h₂, sub_nonneg.mpr h₁',
    (sub_le_sub_left h₁ 1).trans (second_readout h hn)⟩

theorem distance_losses (h : n = 2 * m) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) :
    (∑ j, (1 - s j)) ≤ 16 / (n : ℝ) ^ 3 ∧
    deficit (tests n) (fun _ => 1) s ≤ 8 / (n : ℝ) ^ 2 := by
  obtain ⟨h₀, h₂, _, hb⟩ := distance_scores h hn hd
  have hw : weight (tests n 1) = (n : ℝ) / 2 := by
    change weight (reflection (1 : ZMod n)) = _
    simp [weight, (half_rank h hn).1, (half_rank h hn).2]
  constructor
  · simpa only [Fin.sum_univ_three, h₀, h₂, sub_self, zero_add, add_zero] using hb
  · simp only [deficit, Fin.sum_univ_three, h₀, h₂, abs_one, div_one, sub_self,
      mul_zero, zero_add, add_zero, hw]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n : ℝ) / 2)).trans_eq ?_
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
theorem distance_error (h : n = 2 * m)
    {B : Type} [Fintype B] [DecidableEq B]
    (R : B → Matrix (ZMod n) (ZMod n) ℂ) {t : ℝ}
    (hr : Recovers (distanceChannel n) R t) : 1 / 2 ≤ t := by
  obtain ⟨hz, ho⟩ := axis_nontrivial h
  obtain ⟨X, Y, hx, hy, hxy, he⟩ := erased_pair axis_hermitian (axis_projection h) hz ho
  obtain ⟨hp, hq, h₁, h₂⟩ := best_decision hx hxy
  have hf : IsBinaryEffect (liftOne X) := lift_effect ⟨hp, hq⟩
  have hv := hr.2 1 _ (lift_density hx) _ hf
  have hw := hr.2 1 _ (lift_density hy) _ hf
  rw [lift_equal (distanceChannel n) he, lift_trace, h₁, Complex.one_re] at hv
  rw [lift_trace, h₂, Complex.zero_re] at hw
  linarith only [(abs_le.mp hv).1, (abs_le.mp hw).2]

/-- In every even dimension at least four there is a trace-preserving
channel with a fixed obstruction to recovery despite these small losses.
The scores are suprema over all binary effects. -/
theorem three_barrier (h : n = 2 * m) (hn : 3 ≤ n) :
    KrausTracePreserving (distanceChannel n) ∧
    ∃ s : Fin 3 → ℝ, distanceScores n s ∧
      (∑ j, (1 - s j)) ≤ 16 / (n : ℝ) ^ 3 ∧
      deficit (tests n) (fun _ => 1) s ≤ 8 / (n : ℝ) ^ 2 ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B] (R : B → Matrix (ZMod n) (ZMod n) ℂ),
        ∀ t : ℝ, Recovers (distanceChannel n) R t → 1 / 2 ≤ t := by
  obtain ⟨s, hd⟩ := score_exists n
  obtain ⟨hs, hw⟩ := distance_losses h hn hd
  exact ⟨distance_preserving h, s, hd, hs, hw, fun _ _ _ R _ hr => distance_error h R hr⟩

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Even for this one channel, a nonnegative multiplier of the sum
of the shortfalls must be at least n³/32. -/
theorem three_coefficient_lower (h : n = 2 * m) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) {b : ℝ} (hb : 0 ≤ b)
    (R : B → Matrix (ZMod n) (ZMod n) ℂ)
    (hr : Recovers (distanceChannel n) R (b * ∑ j, (1 - s j))) :
    (n : ℝ) ^ 3 / 32 ≤ b := by
  have e := (distance_error h R hr).trans (mul_le_mul_of_nonneg_left (distance_losses h hn hd).1 hb)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at e
  linarith only [e]

/-- With rank weighting the required multiplier is at least n²/16. -/
theorem three_weighted_coefficient_lower (h : n = 2 * m) (hn : 3 ≤ n)
    {s : Fin 3 → ℝ} (hd : distanceScores n s) {b : ℝ} (hb : 0 ≤ b)
    (R : B → Matrix (ZMod n) (ZMod n) ℂ)
    (hr : Recovers (distanceChannel n) R (b * deficit (tests n) (fun _ => 1) s)) :
    (n : ℝ) ^ 2 / 16 ≤ b := by
  have e := (distance_error h R hr).trans (mul_le_mul_of_nonneg_left (distance_losses h hn hd).2 hb)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at e
  linarith only [e]

end
end RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions
