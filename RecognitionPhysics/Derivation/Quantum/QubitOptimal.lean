import RecognitionPhysics.Derivation.Quantum.QubitDamping

namespace RecognitionPhysics.Derivation.Quantum.QubitConstant

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate Matrix
open scoped Kronecker
open scoped ComplexOrder MatrixOrder

noncomputable section


/-- The decoder may have any finite Kraus index. For each channel, the
same decoder must work for every family of available effects and all
calibrations satisfying the stated score hypotheses. -/
def UniformFactor (C : ℝ) : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (K : A → Matrix O (Fin 2) ℂ), KrausTracePreserving K →
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (R : B → Matrix (Fin 2) O ℂ), KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Matrix O O ℂ)) (a c s : Bool → ℝ),
        ScoreData K qubitTests available a c s →
          Recovers K R (C * ∑ j, (1 - s j / |c j|))

theorem deficit_eq (q : ℝ) :
    (∑ _ : Bool, (1 - ((1 + q) / 2) / |(1 : ℝ)|)) = 1 - q := by
  rw [Fintype.sum_bool, abs_one]
  ring


/-- Every smaller coefficient fails at arbitrarily small positive total
deficit, even with every binary effect available, unit contrasts and no
offsets. The violating channel has two input and two output dimensions.
Even allowing the decoder to depend on the scores does not help. -/
theorem damping_obstruction (C ε : ℝ) (hc : C < 2) (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ KrausTracePreserving (damp q) ∧
      ScoreData (damp q) qubitTests (fun _ => Set.univ) (fun _ => 0)
        (fun _ => 1) (fun _ => (1+q)/2) ∧
      0 < 1-q ∧ 1-q < ε ∧
      ∀ {A : Type} [Fintype A] [DecidableEq A] (R : A → Q),
        ¬ Recovers (damp q) R (C * (1-q)) := by
  let t := min (min (ε/2) (1/2)) ((2-C)/6)
  have hpos : 0 < t :=
    lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have ht : t ≤ (2-C)/6 := min_le_right _ _
  have hhalf : t ≤ 1/2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsmall : t ≤ ε/2 := le_trans (min_le_left _ _) (min_le_left _ _)
  let q := 1-t
  have hq : 0 < q := by dsimp [q]; linarith
  have hu : q < 1 := by dsimp [q]; linarith
  have hrat : C < (1+q)/(2-q*q) := by
    have hd : 0 < 2-q*q := by nlinarith
    have hc' : C < 2-5*t := by linarith
    apply hc'.trans_le
    apply (le_div_iff₀ hd).mpr
    dsimp [q]
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 12-5*t by linarith)]
  have hl : C*(1-q) < (1-q*q)/(2-q*q) := by
    calc
      _ < (1+q)/(2-q*q)*(1-q) := mul_lt_mul_of_pos_right hrat (sub_pos.mpr hu)
      _ = _ := by ring
  refine ⟨q,hq,hu,damp_tp hq.le hu.le,?_,sub_pos.mpr hu,?_,?_⟩
  · intro j
    refine ⟨one_ne_zero, ?_⟩
    simpa only [abs_one, one_mul] using
      (damp_scores hq.le hu.le j Set.univ (Set.mem_univ _) 0 1).isLUB
  · dsimp [q]
    linarith
  · intro A fa da R hr
    exact (not_le.mpr hl) (recovery_floor hq.le hu.le R hr)


/-- The best uniform linear coefficient for these two tests, in
absolute binary-event probability error, is exactly two. -/
theorem least_factor : IsLeast {C : ℝ | UniformFactor C} 2 := by
  constructor
  · intro A O fa fo da eo K hk
    obtain ⟨R,hr,ht⟩ := twice_deficit K hk
    exact ⟨A ⊕ O,inferInstance,inferInstance,R,hr,ht⟩
  · intro C hC
    change UniformFactor C at hC
    by_contra! h
    obtain ⟨q,_,_,hk,hs,_,_,hbad⟩ := damping_obstruction C 1 h zero_lt_one
    obtain ⟨A,fa,da,R,_,ht⟩ := hC (damp q) hk
    have hh := ht _ _ _ _ hs
    rw [deficit_eq] at hh
    exact hbad R hh

theorem one_impossible : ¬ UniformFactor 1 := by
  intro h
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (least_factor.2 h)

end
end RecognitionPhysics.Derivation.Quantum.QubitConstant
