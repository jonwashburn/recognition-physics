import RecognitionPhysics.Derivation.Quantum.QubitFlagScore

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
  {K : A → Matrix O (Fin 2) ℂ} {F : Bool → Matrix O O ℂ} {D q t : ℝ}

omit [Fintype O] in
theorem scaled_effect {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) {G : Matrix O O ℂ}
    (hg : IsBinaryEffect G) : IsBinaryEffect (p • G) := by
  refine ⟨hg.1.smul hp, ?_⟩
  rw [show (1 : Matrix O O ℂ) - p • G = (1-p) • G + (1-G) by module]
  exact (hg.1.smul (sub_nonneg.mpr hu)).add hg.2

omit [DecidableEq A] in
theorem scaled_signal (hk : KrausTracePreserving K) (p : ℝ) (F : Bool → Matrix O O ℂ) :
    signal K (fun j => p • F j) = p * signal K F := by
  have he (j : Bool) :
      guessingSuccess K (readout j) (other j) (p • F j) =
        p * guessingSuccess K (readout j) (other j) (F j) + (1-p)/2 := by
    rw [guessingSuccess, guessingSuccess, effectProbability_complement _ hk (other_density j).2,
      effectProbability_complement _ hk (other_density j).2]
    simp only [effectProbability, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    ring
  rw [signal, signal, he, he]
  ring

omit [DecidableEq A] in
/-- For a fixed channel with full signal r, the attainable deficits as
the available sets vary are exactly [1-r,1+r]. One effect per test
suffices for every value in this interval. -/
theorem attainable_iff (hk : KrausTracePreserving K) (hF : Maxima K F) (D : ℝ) :
    (∃ available a c s, ScoreData K qubitTests available a c s ∧
      (∑ j, (1 - s j / |c j|)) = D) ↔ |1-D| ≤ signal K F := by
  constructor
  · rintro ⟨_, _, _, _, hd, rfl⟩
    exact restricted_signal hk hF hd
  intro hs
  obtain ⟨p, hp, hu, he⟩ := fraction (abs_nonneg _) hs
  have hg (j) := scaled_effect hp hu (hF j).1
  have hsignal := (scaled_signal hk p F).trans he
  rw [signal] at hsignal
  rcases le_total D 1 with hl | hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hsignal
    refine ⟨_, _, _, _, singleton_data K _ hg _ (fun _ => rfl), ?_⟩
    rw [Fintype.sum_bool]
    simp only [abs_one, div_one]
    linarith only [hsignal]
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hsignal
    have hc (j) : IsBinaryEffect (1-p • F j) := ⟨(hg j).2, by simpa using (hg j).1⟩
    refine ⟨_, _, _, _, singleton_data K _ hc _ (fun j => complement_score hk j (p • F j)), ?_⟩
    rw [Fintype.sum_bool]
    simp only [abs_one, div_one]
    linarith only [hsignal]

/-- A full-access bound at a fixed signal already covers every better
channel. The decoder depends only on the channel and the target signal. -/
theorem recover_above (h : FullBudget (1-q) t) (hq : 0 ≤ q)
    (hk : KrausTracePreserving K) (hF : Maxima K F) (hs : q ≤ signal K F) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (R : B → Matrix (Fin 2) O ℂ),
      Recovers K R t := by
  obtain ⟨p, hp, hu, he⟩ := fraction hq hs
  have ht := erase_tp O hp hu
  obtain ⟨B, fb, db, R, _, hr⟩ :=
    h (compose (erase O p) K) (trace_preserving_compose ht hk)
  have hm := flag_maxima hk hp hu hF
  have hd := maxima_data hm
  refine ⟨B × Option O, inferInstance, inferInstance, compose R (erase O p), transport ht ?_⟩
  apply hr _ _ _ hd
  have hs' := full_signal hm hd
  rw [flag_signal hk hp hu, he] at hs'
  linarith only [hs']

/-- Weaken access to the two decisions. Choose the decoder before
quantifying over available effects, calibrations and scores. -/
theorem budget_of_full (h : FullBudget (1-|1-D|) t) : Budget D t := by
  intro A O fa fo da de K hk
  obtain ⟨F, hF⟩ := maxima_exist K
  by_cases hs : |1-D| ≤ signal K F
  · obtain ⟨B, fb, db, R, hr⟩ := recover_above h (abs_nonneg _) hk hF hs
    exact ⟨B, fb, db, R, hr.1, fun _ _ _ _ _ _ => hr⟩
  · obtain ⟨B, fb, db, R, ht, _⟩ := h K hk
    refine ⟨B, fb, db, R, ht, ?_⟩
    intro available a c s hd he
    exact (hs (he ▸ restricted_signal hk hF hd)).elim

/-- For deficits above one, choose only the complementary optimal effects.
Below one, full access itself supplies the required scores. -/
theorem full_of_budget (h : Budget D t) : FullBudget (1-|1-D|) t := by
  intro A O fa fo da de K hk
  obtain ⟨B, fb, db, R, ht, hr⟩ := h K hk
  refine ⟨B, fb, db, R, ht, ?_⟩
  intro a c s hd he
  rcases le_total D 1 with hl | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_sub_cancel] at he
    exact hr _ _ _ _ hd he
  · obtain ⟨F, hF⟩ := maxima_exist K
    have hc (j) : IsBinaryEffect (1-F j) := ⟨(hF j).1.2, by simpa using (hF j).1.1⟩
    apply hr _ _ _ _ (singleton_data K _ hc _ (fun j => complement_score hk j (F j)))
    have hs := full_signal hF hd
    rw [he, abs_of_nonpos (sub_nonpos.mpr hu), signal] at hs
    rw [Fintype.sum_bool]
    simp only [abs_one, div_one]
    linarith only [hs]

/-- Exact equality of the feasible error budgets. This also covers the
zero-signal case. Outside [0,2] the requested scores are unattainable. -/
theorem budget_iff (D t : ℝ) : Budget D t ↔ FullBudget (1-|1-D|) t :=
  ⟨full_of_budget, budget_of_full⟩

theorem optimum_eq (D : ℝ) : optimum D = fullOptimum (1-|1-D|) := by
  unfold optimum fullOptimum
  congr 1
  ext t
  exact budget_iff D t

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection
