import RecognitionPhysics.Derivation.Quantum.SharpPolar

namespace RecognitionPhysics.Derivation.Quantum.SharpRate

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {I O A J N : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] [Fintype J]
  [Fintype N] [DecidableEq N]

/-- Sum of squared commutators with the positive spectral projections. -/
def penalty (S : J → Matrix I I ℂ) (X : Matrix I I ℂ) : ℝ :=
  ∑ j, energy (positiveProjection (S j) * X - X * positiveProjection (S j))

/-- A lower spectral bound on the traceless subspace. -/
def Gap (S : J → Matrix I I ℂ) (κ : ℝ) : Prop :=
  ∀ X : Matrix I I ℂ, X.trace = 0 → κ * energy X ≤ penalty S X

private theorem penalty_pos [Nonempty I] {S : J → Matrix I I ℂ}
    (hs : ScalarJointCommutant S) (X : Matrix I I ℂ)
    (ht : X.trace = 0) (hn : X ≠ 0) : 0 < penalty S X := by
  by_contra! h
  have he : penalty S X = 0 :=
    le_antisymm h (Finset.sum_nonneg fun _ _ => energy_nonneg _)
  have hc (j : J) : X * S j = S j * X := by
    unfold penalty at he
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => energy_nonneg _)).mp he j
      (Finset.mem_univ _)
    have hh := sub_eq_zero.mp ((energy_zero_iff _).mp hj)
    have h₂ : S j = (2 : ℂ) • positiveProjection (S j) - 1 := by
      unfold positiveProjection
      module
    rw [h₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hh]
  obtain ⟨c,rfl⟩ := hs X hc
  rw [trace_smul, trace_one, smul_eq_mul] at ht
  have hz : c = 0 := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  exact hn (by simp [hz])

omit [DecidableEq I] in
private theorem energy_scale (X : Matrix I I ℂ) (c : ℝ) :
    energy (c • X) = c ^ 2 * energy X := by
  simp only [energy, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Complex.smul_re, smul_eq_mul]
  ring


open scoped Matrix.Norms.L2Operator

/-- The qualitative scalar-commutant condition suffices for a strictly
positive gap. No output or ancillary index enters this estimate. -/
theorem exists_gap [Nonempty I] {S : J → Matrix I I ℂ} (hs : ScalarJointCommutant S) :
    ∃ κ : ℝ, 0 < κ ∧ Gap S κ := by
  letI : ProperSpace (Matrix I I ℂ) := FiniteDimensional.proper ℂ _
  let C := Metric.sphere (0 : Matrix I I ℂ) 1 ∩ {X | X.trace = 0}
  have he (X : Matrix I I ℂ) (hx : X ∈ C) : X ≠ 0 := by
    intro h
    have ht := hx.1
    simp [h] at ht
  have hc : IsCompact C := (isCompact_sphere _ _).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hpos (X : Matrix I I ℂ) (hx : X ∈ C) : 0 < energy X :=
    lt_of_le_of_ne (energy_nonneg X) fun h => he X hx ((energy_zero_iff X).mp h.symm)
  have hunit : ∃ κ : ℝ, 0 < κ ∧ ∀ X ∈ C, κ * energy X ≤ penalty S X := by
    by_cases hn : C.Nonempty
    · have hp : Continuous (penalty S) := by
        unfold penalty energy
        fun_prop
      have hq : Continuous (energy (O := I) (I := I)) := by unfold energy; fun_prop
      obtain ⟨X,hx,hm⟩ := hc.exists_isMinOn hn
        (hp.continuousOn.div hq.continuousOn fun Y hy => (hpos Y hy).ne')
      exact ⟨_, div_pos (penalty_pos hs X hx.2 (he X hx)) (hpos X hx),
        fun Y hy => (le_div_iff₀ (hpos Y hy)).mp (hm hy)⟩
    · exact ⟨1, one_pos, fun X hx => (hn ⟨X,hx⟩).elim⟩
  obtain ⟨κ,hκ,hu⟩ := hunit
  refine ⟨κ,hκ,fun X ht => ?_⟩
  by_cases hn : X = 0
  · simp [hn, energy, penalty]
  let c := ‖X‖⁻¹
  have hc' : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hx : c • X ∈ C := ⟨by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hc'.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn), by simp [ht]⟩
  have h := hu _ hx
  simp only [penalty, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, energy_scale,
    ← Finset.mul_sum] at h
  rw [mul_left_comm κ] at h
  exact le_of_mul_le_mul_left h (pow_pos hc' _)


/-- The traceless part of a matrix. -/
def residual (X : Matrix I I ℂ) := X - (X.trace / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ)

/-- Total traceless squared mass of the blocks. -/
def residualMass (B : Matrix (A × I) (A × I) ℂ) : ℝ :=
  ∑ a, ∑ b, energy (residual (blockAt B a b))

theorem residual_gap [Nonempty I] {S : J → Matrix I I ℂ} {κ : ℝ}
    (hg : Gap S κ) (X : Matrix I I ℂ) : κ * energy (residual X) ≤ penalty S X := by
  have ht : (residual X).trace = 0 := by
    rw [residual, trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀, sub_self]
    exact_mod_cast Fintype.card_ne_zero
  have h := hg _ ht
  have he (P : Matrix I I ℂ) : P * residual X - residual X * P = P * X - X * P := by
    simp only [residual, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  simpa only [penalty, he] using h

/-- Each signed contrast is nonzero and each supplied value is the
supremum over the actual available effects. -/
def ScoreData (K : A → Matrix O I ℂ) (S : J → Matrix I I ℂ)
    (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ) : Prop :=
  ∀ j, c j ≠ 0 ∧ IsLUB (orientedScores (available j) (a j) (c j) K
    (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j)))) (s j)

/-- Rank-weighted deficit, normalized by the unsigned contrast. -/
def deficit (S : J → Matrix I I ℂ) (c s : J → ℝ) : ℝ :=
  ∑ j, weight (S j) * (1 - s j / |c j|)

omit [Fintype J] in
private theorem test_bound (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    (R : Matrix (A × I) O ℂ)
    (hb : (R * pack K).PosSemidef) (hr : Rᴴ * R * pack K = pack K)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    {S : J → Matrix I I ℂ} (hs : Sharp S)
    {available : J → Set (Matrix O O ℂ)} {a c s : J → ℝ}
    (hd : ScoreData K S available a c s) (j : J) :
    ∑ x, ∑ y, energy (positiveProjection (S j) * blockAt (R * pack K) x y -
        blockAt (R * pack K) x y * positiveProjection (S j)) ≤
      4 * (weight (S j) * (1 - s j / |c j|)) := by
  let ρ := projectorState (positiveProjection (S j))
  let σ := projectorState (negativeProjection (S j))
  obtain ⟨F,hf,hm⟩ := exists_maximizing_effect K ρ σ
  have h₁ := block_estimate K R hb hr hp _ _ hf.1.isHermitian
    (positiveProjection_hermitian (hs.hermitian j))

  have h₂ : s j / |c j| ≤ guessingSuccess K ρ σ F := by
    apply (div_le_iff₀ (abs_pos.mpr (hd j).1)).mpr
    rw [mul_comm]
    apply (hd j).2.2
    rintro x ⟨G,_,hg,rfl⟩
    rw [orientedScore_eq]
    exact mul_le_mul_of_nonneg_left (hm _ hg) (abs_nonneg _)
  have h₃ : 0 ≤ weight (S j) :=
    le_trans (Complex.nonneg_iff.mp (projection_posSemidef
      (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j))).trace_nonneg).1 (le_max_left _ _)
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (test_error K hk hs j hf) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [← mul_assoc, ← mul_assoc]
  have he := mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1) h₃
  dsimp [ρ, σ] at he
  linarith only [he]

/-- Bound on the residual mass, uniform in both the number of Kraus
operators and the output dimension. -/
theorem mass_bound [Nonempty I] (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    (R : Matrix (A × I) O ℂ)
    (hb : (R * pack K).PosSemidef) (hr : Rᴴ * R * pack K = pack K)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    {S : J → Matrix I I ℂ} (hs : Sharp S)
    {κ : ℝ} (hg : Gap S κ)
    {available : J → Set (Matrix O O ℂ)} {a c s : J → ℝ}
    (hd : ScoreData K S available a c s) :
    κ * residualMass (R * pack K) ≤ 4 * deficit S c s := by
  let B := R * pack K
  have h : κ * residualMass B ≤ ∑ x, ∑ y, penalty S (blockAt B x y) := by
    simp only [residualMass, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => residual_gap hg _
  apply h.trans
  unfold penalty deficit
  rw [Finset.mul_sum]
  simp_rw [show ∀ x, (∑ y, ∑ j, energy (positiveProjection (S j) * blockAt B x y -
      blockAt B x y * positiveProjection (S j))) =
      ∑ j, ∑ y, energy (positiveProjection (S j) * blockAt B x y -
      blockAt B x y * positiveProjection (S j)) from fun x => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => test_bound K hk R hb hr hp hs hd j

end
end RecognitionPhysics.Derivation.Quantum.SharpRate

