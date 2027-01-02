import RecognitionPhysics.Derivation.Quantum.SampledEffects

namespace RecognitionPhysics.Derivation.Quantum.AvailableEffects

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open Matrix SharpCriterion SharpRate BornBridge UnitaryStep Generator
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A I J : Type} [Fintype A] [Fintype I]
  [DecidableEq I]
  {K : A → Matrix I I ℂ} {U : Matrix I I ℂ} {S : J → Matrix I I ℂ}

variable {L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}
    {read : (Fin 1 × I × I → ℂ) → ℝ}

/-- Calibrating a single allowed binary effect reports its success
probability, for either sign of the contrast. -/
theorem score_value {r : (A × I × I → ℂ) → ℝ} (hr : ReadLaw r)
    (hk : KrausTracePreserving K) (hs : Sharp S) (hu : Uᴴ * U = 1)
    {a c s : J → ℝ} (hd : BranchData r K S (predicted U S) a c s) (j : J) :
    s j / |c j| = guessingSuccess K
      (projectorState (positiveProjection (S j))) (projectorState (negativeProjection (S j)))
      (U * positiveProjection (S j) * Uᴴ) := by
  obtain ⟨hc,he⟩ := (data_iff hr hk hs |>.mp hd) j
  apply (div_eq_iff (abs_ne_zero.mpr hc)).mpr
  rw [mul_comm,← orientedScore_eq (a j)]
  apply he.unique
  apply IsGreatest.isLUB
  constructor
  · exact ⟨_,rfl,predicted_effect hu hs j,rfl⟩
  · rintro _ ⟨F,hf,_,rfl⟩
    rw [show F = _ from Set.mem_singleton_iff.mp hf]

theorem rank_probability (V : ℝ → Matrix I I ℂ) (t : ℝ)
    {P : Matrix I I ℂ} (ha : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0)
    (F : Matrix I I ℂ) :
    P.trace.re * effectProbability (step V t) (projectorState P) F =
      (F * action V t P).trace.re := by
  have hz := projection_trace_ne_zero ha hp hn
  have hr : (P.trace.re : ℂ) = P.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (projection_posSemidef ha hp).trace_nonneg).2
  rw [effectProbability,report_state,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have r (x : ℝ) (z : ℂ) : x * z.re = ((x : ℂ) * z).re := by simp
  rw [r,hr,← mul_assoc,mul_inv_cancel₀ hz,one_mul]

/-- For two unitary evolutions the two misclassification probabilities
become equal after multiplying each by the rank of its input space. -/
theorem balanced_errors (h : Interpolation K H W) (k : Interpolation L G V)
    (hs : Sharp S) (t : ℝ) (j : J) :
    let P := positiveProjection (S j)
    let Q := negativeProjection (S j)
    let F := action W t P
    P.trace.re * (1 - effectProbability (step V t) (projectorState P) F) =
      Q.trace.re * effectProbability (step V t) (projectorState Q) F := by
  intro P Q F
  have ha : P.IsHermitian := positiveProjection_hermitian (hs.hermitian j)
  have hp : P * P = P := positiveProjection_idempotent (hs.involution j)
  have hb : Q.IsHermitian := negativeProjection_hermitian (hs.hermitian j)
  have hq : Q * Q = Q := negativeProjection_idempotent (hs.involution j)
  have ht : F.trace = P.trace := (projection_action h t ha hp).2.2
  have he : action V t P + action V t Q = 1 := by
    rw [action,action,← Matrix.add_mul,← Matrix.mul_add,show P + Q = 1 from projections_add _,
      Matrix.mul_one,Matrix.mul_eq_one_comm.mp (k.2.2.2.2.2.1 t)]
  rw [mul_sub,mul_one,rank_probability V t ha hp (hs.positive j),
    rank_probability V t hb hq (hs.negative j),sub_eq_iff_eq_add',← Complex.add_re,
    ← trace_add,← Matrix.mul_add,he,Matrix.mul_one,ht]

/-- Harmonic mean of the two ranks. The success probability gives
equal weight to the two normalized preparations. -/
def rankFactor (D : Matrix I I ℂ) : ℝ :=
  let p := (positiveProjection D).trace.re
  let q := (negativeProjection D).trace.re
  2 * p * q / (p + q)

theorem score_loss [Nonempty I] (h : Interpolation K H W) (k : Interpolation L G V)
    (hr : ReadLaw read) (hs : Sharp S) (t : ℝ) {a c s : J → ℝ}
    (hd : BranchData read (step V t) S (predicted (W t) S) a c s) (j : J) :
    let P := positiveProjection (S j)
    P.trace.re * (1 - effectProbability (step V t) (projectorState P) (action W t P)) =
      rankFactor (S j) * (1 - s j / |c j|) := by
  intro P
  let Q := negativeProjection (S j)
  let F := action W t P
  have hn : P.trace.re + Q.trace.re ≠ 0 := by
    rw [← Complex.add_re,← trace_add,show P + Q = 1 from projections_add _]
    simp [Fintype.card_ne_zero]
  have he := balanced_errors h k hs t j
  rw [score_value hr (step_tp k t) hs (h.2.2.2.2.2.1 t) hd j,guessingSuccess,
    effectProbability_complement _ (step_tp k t) (densities hs j).2.2]
  change P.trace.re * (1 - effectProbability _ _ F) =
    (2 * P.trace.re * Q.trace.re / (P.trace.re + Q.trace.re)) *
      (1 - (effectProbability _ _ F + (1 - effectProbability _ _ F)) / 2)
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  dsimp only [P,Q,F] at *
  linear_combination (positiveProjection (S j)).trace.re * he

/-- The generator's sum of rank-weighted positive misses can be read
directly from the scores at one time, without discarding either branch. -/
theorem generator_loss [Nonempty I] [Fintype J] (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hr : ReadLaw read) (hs : Sharp S) (t : ℝ) {a c s : J → ℝ}
    (hd : BranchData read (step (path G) t) S (predicted (path H t) S) a c s) :
    (∑ j, (positiveProjection (S j)).trace.re * (-errors S t H G j)) =
    ∑ j, rankFactor (S j) * (1 - s j / |c j|) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [errors,neg_sub]
  exact score_loss (path_step hh) (path_step hg) hr hs t hd j

end
end RecognitionPhysics.Derivation.Quantum.AvailableEffects
