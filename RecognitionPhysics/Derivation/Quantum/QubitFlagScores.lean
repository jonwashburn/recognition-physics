import RecognitionPhysics.Derivation.Quantum.QubitCeiling

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged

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

variable {F : Type} [Fintype F] [DecidableEq F]

def block (P : Out F) (f : F) := (put f)ᴴ * P * put f

theorem block_effect {P : Out F} (h : IsBinaryEffect P) (f : F) :
    IsBinaryEffect (block P f) := by
  refine ⟨h.1.conjTranspose_mul_mul_same (put f),?_⟩
  have he := h.2.conjTranspose_mul_mul_same (put f)
  rwa [Matrix.mul_sub, Matrix.mul_one,Matrix.sub_mul,put_id] at he

def lift (E : F → Q) : Out F := ∑ f, put f * E f * (put f)ᴴ

theorem lift_effect {E : F → Q} (h : ∀ f, IsBinaryEffect (E f)) :
    IsBinaryEffect (lift E) := by
  constructor
  · exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg (fun f _ =>
      Matrix.nonneg_iff_posSemidef.mpr ((h f).1.mul_mul_conjTranspose_same (put f))))
  · rw [← put_sum,lift,← Finset.sum_sub_distrib]
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro f _
    have he := (h f).2.mul_mul_conjTranspose_same (put f)
    apply Matrix.nonneg_iff_posSemidef.mpr
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at he

theorem block_lift (E : F → Q) (f : F) : block (lift E) f = E f := by
  simp only [block,lift,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_eq_single f]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,put_id,Matrix.one_mul,
      Matrix.mul_assoc,put_id,Matrix.mul_one]
  · intro g _ hg
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pull_put,if_neg hg.symm]
    simp
  · simp

def Mixture.signal (M : Mixture F) (P : Out F) (j : Bool) :=
  (P * krausReport M.K (qubitTests j)).trace.re

def Mixture.capacity (M : Mixture F) := ∑ f, strength (M.p f)

theorem Mixture.signal_eq (M : Mixture F) (P : Out F) (j : Bool) :
    M.signal P j = ∑ f, ∑ i, M.p f i * (block P f * step (M.U f i) j).trace.re := by
  simp only [signal,M.channel,Matrix.mul_sum,Matrix.mul_smul,trace_sum,
    Complex.re_sum,trace_smul,Complex.smul_re,smul_eq_mul]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [trace_mul_cycle']
  simp only [block,step,Matrix.mul_assoc]

theorem Mixture.signal_le (M : Mixture F) {P S : Out F}
    (hp : IsBinaryEffect P) (hs : IsBinaryEffect S) :
    M.signal P false + M.signal S true ≤ 2 * M.capacity := by
  rw [M.signal_eq,M.signal_eq,capacity,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  exact weighted_gain (M.unit f) (M.sorted f) (block_effect hp f) (block_effect hs f)


theorem Mixture.reading (M : Mixture F) (j : Bool) (P : Out F) :
    guessingSuccess M.K (readout j) (other j) P = (1 + M.signal P j) / 2 := by
  have he : krausReport M.K (qubitTests j) =
      krausReport M.K (readout j) - krausReport M.K (other j) := by
    rw [← projections_sub (qubitTests j)]
    simp only [readout,other,krausReport,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [signal,guessingSuccess,effectProbability_complement _ M.tp (other_density j).2,he,
    Matrix.mul_sub,trace_sub,Complex.sub_re]
  unfold effectProbability
  ring

theorem Mixture.reverse (M : Mixture F) (P : Out F) (j : Bool) :
    M.signal (1-P) j = -M.signal P j := by
  rw [signal,signal,Matrix.sub_mul,Matrix.one_mul,trace_sub,krausReport_trace _ M.tp,tests_zero]
  simp

theorem Mixture.score_bound (M : Mixture F)
    {available : Bool → Set (Out F)} {a c s : Bool → ℝ}
    (h : ScoreData M.K qubitTests available a c s) :
    |1 - ∑ j, (1 - s j / |c j|)| ≤ M.capacity := by
  rw [Fintype.sum_bool]
  have h' (r : ℝ) :
      ∃ P S : Out F, IsBinaryEffect P ∧ IsBinaryEffect S ∧
        r*(1 - ((1 - s true / |c true|) + (1 - s false / |c false|))) ≤
          r*(M.signal P false + M.signal S true)/2 := by
    obtain ⟨P,hp,ep⟩ := compare_score M.K h false r
    obtain ⟨S,hs,es⟩ := compare_score M.K h true r
    rw [M.reading] at ep es
    exact ⟨P,S,hp,hs,by linarith only [ep,es]⟩
  refine abs_le.mpr ⟨?_,?_⟩
  · obtain ⟨P,S,hp,hs,he⟩ := h' (-1)
    have hb := M.signal_le (P := 1-P) (S := 1-S)
      ⟨hp.2,by simpa using hp.1⟩ ⟨hs.2,by simpa using hs.1⟩
    rw [M.reverse,M.reverse] at hb
    linarith only [he,hb]
  · obtain ⟨P,S,hp,hs,he⟩ := h' 1
    linarith only [he,M.signal_le hp hs]


/-- A simultaneous saturation witness. -/
def Attains (M : Mixture F) (P : Bool → Out F) : Prop :=
  (∀ j, IsBinaryEffect (P j)) ∧
    M.signal (P false) false + M.signal (P true) true = 2 * M.capacity

def scores (M : Mixture F) (P : Bool → Out F) (j : Bool) :=
  guessingSuccess M.K (readout j) (other j) (P j)

theorem Attains.full {M : Mixture F} {P : Bool → Out F} (h : Attains M P) :
    ScoreData M.K qubitTests (fun _ => Set.univ) (fun _ => 0)
      (fun _ => 1) (scores M P) := by
  intro j
  refine ⟨one_ne_zero,?_⟩
  change IsLUB (orientedScores _ _ _ M.K
    (projectorState (readout j)) (projectorState (other j))) _
  simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul]
  apply IsGreatest.isLUB
  constructor
  · refine ⟨P j,Set.mem_univ _,h.1 j,?_⟩
    rw [orientedScore_eq,abs_one,one_mul,scores]
  · rintro _ ⟨E,_,he,rfl⟩
    rw [orientedScore_eq,abs_one,one_mul,scores,M.reading,M.reading]
    cases j
    · linarith only [M.signal_le he (h.1 true),h.2]
    · linarith only [M.signal_le (h.1 false) he,h.2]

theorem Attains.deficit {M : Mixture F} {P : Bool → Out F} (h : Attains M P) :
    ∑ j, (1 - scores M P j / |(1:ℝ)|) = 1 - M.capacity := by
  simp only [Fintype.sum_bool,scores,M.reading,abs_one,div_one]
  linarith only [h.2]

theorem Attains.restricted {M : Mixture F} {P : Bool → Out F} (h : Attains M P)
    {D : ℝ} (hD : |1-D| = M.capacity) :
    ∃ (available : Bool → Set (Out F)) (s : Bool → ℝ),
      ScoreData M.K qubitTests available (fun _ => 0) (fun _ => 1) s ∧
      ∑ j, (1 - s j / |(1:ℝ)|) = D := by
  rcases le_total 0 (1-D) with hd|hd
  · rw [abs_of_nonneg hd] at hD
    exact ⟨_,_,h.full,by rw [h.deficit]; linarith⟩
  · rw [abs_of_nonpos hd] at hD
    let E := fun j => (1 : Out F) - P j
    have he (j : Bool) : IsBinaryEffect (E j) :=
      ⟨(h.1 j).2,by simp [E,(h.1 j).1]⟩
    refine ⟨_,_,singleton_data M.K E he (scores M E) (fun _ => rfl),?_⟩
    simp only [Fintype.sum_bool,scores,M.reading,E,M.reverse,abs_one,div_one]
    linarith only [h.2,hD]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
