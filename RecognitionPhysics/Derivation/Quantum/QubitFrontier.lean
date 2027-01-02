import RecognitionPhysics.Derivation.Quantum.QubitBisector
import RecognitionPhysics.Derivation.Quantum.QubitBinaryRecovery

/-!
# Pointwise qubit recovery

The least admissible errors are determined at five deficits.
The inequalities elsewhere leave a gap.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise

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

/-- The nonnegative deficit range seen when every effect is available. -/
def FullBudget (D t : ℝ) : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (K : A → Matrix O (Fin 2) ℂ), KrausTracePreserving K →
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (R : B → Matrix (Fin 2) O ℂ), KrausTracePreserving R ∧
      ∀ (a c s : Bool → ℝ),
        ScoreData K qubitTests (fun _ => Set.univ) a c s →
        (∑ j, (1 - s j / |c j|)) = D → Recovers K R t

theorem budget_full {D t : ℝ} (h : Budget D t) : FullBudget D t := by
  intro A O fa fo da do' K hk
  obtain ⟨B,fb,db,R,hr,hh⟩ := h K hk
  exact ⟨B,fb,db,R,hr,hh _⟩

theorem full_binary_lower {η x t : ℝ} (h : FullBudget (1-η*cosine) t)
    (hp : 0 ≤ η) (hu : η ≤ 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    binaryLoss η x ≤ t := by
  obtain ⟨K,hk,hb⟩ := report_exists hp hu
  obtain ⟨B,fb,db,R,_,hr⟩ := h K hk
  have he : ScoreData K qubitTests (fun _ => Set.univ) (fun _ => 0)
      (fun _ => 1) (fun _ => (1+η*cosine)/2) := by
    intro j
    refine ⟨one_ne_zero,?_⟩
    simpa only [abs_one,one_mul] using
      (report_scores hk hb hp j Set.univ (Set.mem_univ _) 0 1).isLUB
  exact report_lower hb hp hx hy (hr _ _ _ he (deficit_eq _))

theorem exact_bisector {D : ℝ} (hd : |1-D| = cosine) :
    IsLeast {t | Budget D t} (1/2) := by
  have he : (1-D)^2 = 1/2 := by rw [← sq_abs,hd,sq,cosine_sq]
  constructor
  · have hu : Budget D (curve D) := pointwise_upper D
    norm_num [curve,he] at hu
    exact @hu
  · intro t ht
    have hl := binary_lower ht (show |1-D| = 1*cosine by rw [one_mul,hd])
      zero_le_one le_rfl (x := 1/2) (by norm_num) (by norm_num)
    norm_num [binaryLoss] at hl
    exact hl

theorem exact_erasure : IsLeast {t | Budget 1 t} (3/4) := by
  constructor
  · have hu : Budget 1 (curve 1) := pointwise_upper 1
    norm_num [curve] at hu
    exact @hu
  · intro t ht
    have hl := binary_lower ht (show |1-(1:ℝ)| = 0*cosine by norm_num)
      le_rfl zero_le_one (x := 1/2) (by norm_num) (by norm_num)
    norm_num [binaryLoss] at hl
    exact hl

theorem exact_end {D : ℝ} (hd : |1-D| = 1) : IsLeast {t | Budget D t} 0 := by
  have he : (1-D)^2 = 1 := by rw [← sq_abs,hd,one_pow]
  constructor
  · have hu : Budget D (curve D) := pointwise_upper D
    norm_num [curve,he] at hu
    exact @hu
  · intro t ht
    have hl := damping_lower ht hd.le
    norm_num [hd] at hl
    exact hl

theorem exact_full_bisector : IsLeast {t | FullBudget (1-cosine) t} (1/2) := by
  constructor
  · exact budget_full (exact_bisector (D := 1-cosine)
      (by rw [sub_sub_cancel,abs_of_pos cosine_pos])).1
  · intro t ht
    have hl := full_binary_lower (η := 1) (x := 1/2) (t := t)
      (by rw [one_mul]; exact ht) zero_le_one le_rfl (by norm_num) (by norm_num)
    norm_num [binaryLoss] at hl
    exact hl

theorem exact_full_erasure : IsLeast {t | FullBudget 1 t} (3/4) := by
  constructor
  · exact budget_full exact_erasure.1
  · intro t ht
    have hl := full_binary_lower (η := 0) (x := 1/2) (t := t)
      (by rw [zero_mul,sub_zero]; exact ht) le_rfl zero_le_one (by norm_num) (by norm_num)
    norm_num [binaryLoss] at hl
    exact hl

/-- Exact minimax error for the binary family. -/
def binaryCurve (η : ℝ) :=
  if 1-η ≤ η^2 then 1/(1+η) else 1 - 1/(1+Real.sqrt (1-η))^2

theorem probe_optimum {η : ℝ} (hp : 0 ≤ η) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ binaryLoss η x = binaryCurve η := by
  have h (r : ℝ) (hr : 0 ≤ r) (he : 1-η ≤ r^2) :
      ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ binaryLoss η x = 1 - (η+r^2)/(1+r)^2 := by
    let x := 1/(1+r)
    have hu : 0 < 1 + r := by positivity
    have hx : 1-x = r*x := by
      unfold x
      field_simp
      ring
    refine ⟨x,by unfold x; positivity,by unfold x; rw [div_le_iff₀ hu]; linarith,?_⟩
    have hm : (1-η)*x^2 ≤ (1-x)^2 := by
      rw [hx,mul_pow]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    rw [binaryLoss,max_eq_right hm,hx]
    unfold x
    field_simp
    ring
  rw [binaryCurve]
  split
  · rename_i he
    have hh : 1 - (η+η^2)/(1+η)^2 = 1/(1+η) := by
      field_simp
      ring
    rw [← hh]
    exact h η hp he
  · rename_i he
    have hs := Real.sq_sqrt (show 0 ≤ 1-η by linarith [sq_nonneg η])
    have hz := h (Real.sqrt (1-η)) (Real.sqrt_nonneg _) hs.ge
    rw [hs,add_sub_cancel] at hz
    exact hz

theorem decoder_optimum {η : ℝ} (hp : 0 ≤ η) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ decodeError η b = binaryCurve η := by
  rw [binaryCurve]
  split
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    simp only [decodeError,mul_zero,add_zero,sub_zero,mul_one]
    field_simp
    ring
  · rename_i he
    let s := Real.sqrt (1-η)
    have ht : 0 < 1-η := by linarith [sq_nonneg η]
    have hs : 0 < s := Real.sqrt_pos.mpr ht
    have hsq : s^2 = 1-η := Real.sq_sqrt ht.le
    have hlt : η < s := by nlinarith
    let b := (s-η)/(s*(1+s))
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hu : b ≤ 1 := by
      unfold b
      rw [div_le_iff₀ (by positivity : 0 < s*(1+s))]
      nlinarith
    refine ⟨b,hb,hu,?_⟩
    have hA : η + (1-η)*b = 1/(1+s) := by
      unfold b
      rw [← hsq]
      field_simp
      linear_combination hsq
    have hB : 1-b = 1/(s*(1+s)) := by
      unfold b
      field_simp
      linear_combination hsq
    have hAB : 1/(1+s) + 1/(s*(1+s)) = 1/s := by field_simp; ring
    dsimp only [decodeError]
    rw [hA,hB,hAB]
    change 1 - _ = 1 - 1/(1+s)^2
    field_simp

theorem binary_exact {I : Type} [Fintype I] [DecidableEq I] {K : I → Q}
    (hk : KrausTracePreserving K) {η : ℝ} (h : BinaryReport K η) (hp : 0 ≤ η) (hu : η ≤ 1) :
    IsLeast {t : ℝ | ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (R : B → Q), Recovers K R t} (binaryCurve η) := by
  constructor
  · obtain ⟨b,hb,hm,he⟩ := decoder_optimum hp
    obtain ⟨R,hr⟩ := decoder_exists hk h hp hu hb hm
    rw [he] at hr
    exact ⟨Bool × Fin 2,inferInstance,inferInstance,R,hr⟩
  · rintro _ ⟨B,fb,db,R,hr⟩
    obtain ⟨x,hx,hy,he⟩ := probe_optimum hp
    rw [← he]
    exact report_lower h hp hx hy hr

theorem full_damping_lower {D t : ℝ} (h : FullBudget D t) (hd : 0 ≤ D) (hu : D ≤ 1) :
    (1-|1-D| * |1-D|)/(2-|1-D| * |1-D|) ≤ t := by
  let q := 1-D
  have hp : 0 ≤ q := sub_nonneg.mpr hu
  have hq : q ≤ 1 := sub_le_self _ hd
  have he : ScoreData (damp q) qubitTests (fun _ => Set.univ) (fun _ => 0)
      (fun _ => 1) (fun _ => (1+q)/2) := by
    intro j
    refine ⟨one_ne_zero,?_⟩
    simpa only [abs_one,one_mul] using
      (damp_scores hp hq j Set.univ (Set.mem_univ _) 0 1).isLUB
  obtain ⟨B,fb,db,R,_,hr⟩ := h (damp q) (damp_tp hp hq)
  rw [abs_of_nonneg hp]
  exact recovery_floor hp hq R (hr _ _ _ he ((deficit_eq q).trans (sub_sub_cancel _ _)))

def envelope (D : ℝ) :=
  let q := |1-D|
  let d := (1-q*q)/(2-q*q)
  if q ≤ cosine then max d (binaryCurve (q/cosine)) else d

theorem lower_bound {D t : ℝ} (hd : |1-D| ≤ 1) (h : Budget D t) : envelope D ≤ t := by
  have hl := damping_lower h hd
  dsimp only [envelope]
  split
  · rename_i hh
    have hp := div_nonneg (abs_nonneg (1-D)) cosine_pos.le
    have hu := (div_le_one cosine_pos).mpr hh
    obtain ⟨x,hx,hy,he⟩ := probe_optimum hp
    rw [← he]
    exact max_le hl (binary_lower h (div_mul_cancel₀ _ cosine_pos.ne').symm hp hu hx hy)
  · exact hl

theorem full_lower_bound {D t : ℝ} (hd : 0 ≤ D) (hu : D ≤ 1) (h : FullBudget D t) :
    envelope D ≤ t := by
  have hl := full_damping_lower h hd hu
  dsimp only [envelope]
  split
  · rename_i hh
    have hp := div_nonneg (abs_nonneg (1-D)) cosine_pos.le
    have hm := (div_le_one cosine_pos).mpr hh
    obtain ⟨x,hx,hy,he⟩ := probe_optimum hp
    rw [← he]
    have hz : 1 - |1-D| / cosine * cosine = D := by
      rw [div_mul_cancel₀ _ cosine_pos.ne',abs_of_nonneg (sub_nonneg.mpr hu),sub_sub_cancel]
    exact max_le hl (full_binary_lower (t := t) (by rw [hz]; exact @h) hp hm hx hy)
  · exact hl

/-- Infimum of uniform error budgets at one prescribed deficit. -/
def optimum (D : ℝ) := sInf {t : ℝ | Budget D t}

/-- Infimum for channels attaining the prescribed deficit with every effect available. -/
def fullOptimum (D : ℝ) := sInf {t : ℝ | FullBudget D t}

theorem optimum_bounds {D : ℝ} (hd : |1-D| ≤ 1) :
    envelope D ≤ optimum D ∧ optimum D ≤ curve D := by
  have hh : curve D ∈ {t | Budget D t} := @pointwise_upper D
  have hl : ∀ t ∈ {t | Budget D t}, envelope D ≤ t := fun _ h => lower_bound hd h
  exact ⟨le_csInf ⟨_,hh⟩ hl,csInf_le ⟨_,fun _ h => hl _ h⟩ hh⟩

theorem full_optimum_bounds {D : ℝ} (hd : 0 ≤ D) (hu : D ≤ 1) :
    envelope D ≤ fullOptimum D ∧ fullOptimum D ≤ optimum D ∧ optimum D ≤ curve D := by
  have hh : curve D ∈ {t | Budget D t} := @pointwise_upper D
  have hl : ∀ t ∈ {t | FullBudget D t}, envelope D ≤ t :=
    fun _ h => full_lower_bound hd hu h
  have hs : {t | Budget D t} ⊆ {t | FullBudget D t} := fun _ h => @budget_full _ _ h
  exact ⟨le_csInf ⟨_,hs hh⟩ hl,csInf_le_csInf ⟨_,fun _ h => hl _ h⟩ ⟨_,hh⟩ hs,
    (optimum_bounds (D := D) (by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; linarith)).2⟩

theorem exact_full_ideal : IsLeast {t | FullBudget 0 t} 0 := by
  constructor
  · exact budget_full (exact_end (D := 0) (by norm_num)).1
  · intro t h
    have hl := full_damping_lower h le_rfl zero_le_one
    norm_num at hl
    exact hl

/-- These certified bounds still differ at deficit one half. -/
theorem half_interval :
    envelope (1/2) = 2 - Real.sqrt 2 ∧ curve (1/2) = 5/8 ∧ 2 - Real.sqrt 2 < 5/8 := by
  have h := cosine_sq
  have hp := cosine_pos
  have hl : (1:ℝ)/2 ≤ cosine := by nlinarith
  have hu : cosine ≤ 3/4 := by nlinarith
  have hs : (1:ℝ)/2 / cosine = cosine := (div_eq_iff hp.ne').mpr h.symm
  have hc : binaryCurve cosine = 2 - 2*cosine := by
    rw [binaryCurve,if_pos (by nlinarith),div_eq_iff (by linarith : 1 + cosine ≠ 0)]
    nlinarith
  have hm : 2 - Real.sqrt 2 = 2 - 2*cosine := by unfold cosine; ring
  rw [hm]
  refine ⟨?_,by norm_num [curve],by nlinarith⟩
  dsimp only [envelope]
  rw [show |1-(1:ℝ)/2| = 1/2 by norm_num,if_pos hl,hs,hc,max_eq_right]
  linarith

theorem half_bounds :
    2 - Real.sqrt 2 ≤ fullOptimum (1/2) ∧
      fullOptimum (1/2) ≤ optimum (1/2) ∧ optimum (1/2) ≤ 5/8 := by
  rw [← half_interval.1,← half_interval.2.1]
  exact full_optimum_bounds (by norm_num) (by norm_num)

theorem strict_improvement {D : ℝ} (hd : 0 < D) : curve D < 2*D := by
  apply lt_of_le_of_lt (min_le_left _ _)
  nlinarith

section

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq O]
    {K : I → Matrix O (Fin 2) ℂ} {a c s : Bool → ℝ}

theorem score_range (hk : KrausTracePreserving K)
    {available : Bool → Set (Matrix O O ℂ)}
    (hd : ScoreData K qubitTests available a c s) (j : Bool) :
    0 ≤ s j / |c j| ∧ s j / |c j| ≤ 1 := by
  obtain ⟨F,hf,hl⟩ := compare_score K hd j (-1)
  obtain ⟨G,hg,hu⟩ := compare_score K hd j 1
  have h₁ := (guessingSuccess_bounds K hk (readout_density j) (other_density j) hf).1
  have h₂ := (guessingSuccess_bounds K hk (readout_density j) (other_density j) hg).2
  constructor <;> linarith only [h₁,h₂,hl,hu]

theorem deficit_range (hk : KrausTracePreserving K)
    {available : Bool → Set (Matrix O O ℂ)}
    (hd : ScoreData K qubitTests available a c s) :
    |1 - ∑ j, (1 - s j / |c j|)| ≤ 1 := by
  rw [Fintype.sum_bool,abs_le]
  constructor <;> linarith [score_range hk hd false,score_range hk hd true]

theorem full_deficit_range (hk : KrausTracePreserving K)
    (hd : ScoreData K qubitTests (fun _ => Set.univ) a c s) :
    (∑ j, (1 - s j / |c j|)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hl (j : Bool) : 1/2 ≤ s j / |c j| := by
    apply (le_div_iff₀ (abs_pos.mpr (hd j).1)).mpr
    have hm := (hd j).2
    change IsLUB (orientedScores _ _ _ K (projectorState (readout j))
      (projectorState (other j))) (s j) at hm
    simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul] at hm
    apply hm.1
    refine ⟨0,Set.mem_univ _,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,?_⟩
    rw [orientedScore_eq,guessingSuccess,effectProbability_complement _ hk (other_density j).2]
    simp [effectProbability,mul_comm]
  rw [Fintype.sum_bool,Set.mem_Icc]
  constructor <;> linarith [score_range hk hd false,score_range hk hd true,hl true,hl false]

end

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise
