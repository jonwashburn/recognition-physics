import RecognitionPhysics.Derivation.Quantum.QubitFlagScores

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

/-- The masses of branches uniform on one, two, three or four errors. -/
structure Mass where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  total : a + b + c + d = 1

def Mass.q (w : Mass) := w.a + cosine*w.b + w.c/3
def Mass.error (w : Mass) := w.b/2 + 2*w.c/3 + 3*w.d/4

/-- The lower envelope of the three affine majorants. -/
def polygon (q : ℝ) :=
  min ((3-q)/4) (min ((4*cosine-1-q)/(6*cosine-2)) ((1-q)/(2-2*cosine)))

theorem cosine_bounds : 1/2 < cosine ∧ cosine < 1 := by
  constructor <;> nlinarith only [cosine_pos,cosine_sq]

theorem Mass.bound (w : Mass) {q : ℝ} (hq : q ≤ w.q) : w.error ≤ polygon q := by
  obtain ⟨hl,hu⟩ := cosine_bounds
  have hut := congrArg (fun x => cosine*x) w.total
  have a := mul_le_mul_of_nonneg_right hl.le w.ha
  have b := mul_le_mul_of_nonneg_right hu.le w.hb
  have c := mul_le_mul_of_nonneg_right hl.le w.hc
  have d := mul_le_mul_of_nonneg_right hu.le w.hd
  have e := mul_le_mul_of_nonneg_right hl.le w.hd
  unfold Mass.q at hq
  unfold error polygon
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [hq,b,w.ha,w.total]
  · apply (le_div_iff₀ (by linarith only [hl] : 0 < 6*cosine-2)).mpr
    linarith only [hq,a,d,hut,w.total]
  · apply (le_div_iff₀ (by linarith only [hu] : 0 < 2-2*cosine)).mpr
    linarith only [hq,c,e,w.hd,w.total]

/-- Group the four ordered weights by their successive differences. -/
def Mixture.mass {F : Type} [Fintype F] (M : Mixture F) : Mass where
  a := ∑ f, (M.p f 0 - M.p f 1)
  b := ∑ f, 2 * (M.p f 1 - M.p f 2)
  c := ∑ f, 3 * (M.p f 2 - M.p f 3)
  d := ∑ f, 4 * M.p f 3
  ha := Finset.sum_nonneg fun f _ => sub_nonneg.mpr (M.sorted f).h₀
  hb := Finset.sum_nonneg fun f _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (M.sorted f).h₁)
  hc := Finset.sum_nonneg fun f _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (M.sorted f).h₂)
  hd := Finset.sum_nonneg fun f _ => mul_nonneg (by norm_num) (M.sorted f).last
  total := by
    rw [← M.total,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Fin.sum_univ_four]
    ring


variable {F : Type} [Fintype F]

theorem Mixture.q_mass (M : Mixture F) : M.mass.q = M.capacity := by
  simp only [Mass.q,mass,capacity,strength,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  ring

theorem Mixture.error_mass (M : Mixture F) : M.mass.error = 1 - M.rate := by
  rw [Mass.error,mass,rate,← M.total]
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Fin.sum_univ_four]
  ring

variable [DecidableEq F]

theorem Mixture.uniform (M : Mixture F)
    {available : Bool → Set (Out F)} {a c s : Bool → ℝ}
    (h : ScoreData M.K qubitTests available a c s) :
    Recovers M.K M.R (polygon |1 - ∑ j, (1 - s j / |c j|)|) := by
  have he := M.mass.bound ((M.score_bound h).trans_eq M.q_mass.symm)
  rw [M.error_mass] at he
  exact ⟨M.decode_tp, fun d X hx P hp => (M.recovery.2 d X hx P hp).trans he⟩

/-- The three exposed edges are realized by mixing adjacent vertices. -/
theorem mass_exists {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ 1) :
    ∃ w : Mass, w.q = q ∧ w.error = polygon q := by
  suffices h : ∃ w : Mass, w.q = q ∧ polygon q ≤ w.error by
    obtain ⟨w,he,ht⟩ := h
    exact ⟨w,he,(w.bound he.ge).antisymm ht⟩
  obtain ⟨hc,hd⟩ := cosine_bounds
  rcases le_total q (1/3) with h|h
  · refine ⟨⟨0,0,3*q,1-3*q,le_rfl,le_rfl,by linarith,by linarith,by ring⟩,?_,
        (min_le_left _ _).trans ?_⟩
    · simp [Mass.q]
    · simp only [Mass.error]; linarith
  rcases le_total q cosine with k|k
  · let b := (3*q - 1)/(3*cosine - 1)
    have hb : b * (3*cosine - 1) = 3*q - 1 := div_mul_cancel₀ _ (by linarith)
    have hs : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have ht : b ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    refine ⟨⟨0,b,1-b,0,le_rfl,hs,sub_nonneg.mpr ht,le_rfl,by ring⟩,?_,
        (min_le_of_right_le (min_le_left _ _)).trans ?_⟩
    · simp only [Mass.q]; linarith only [hb]
    · apply (div_le_iff₀ (by linarith)).mpr
      simp only [Mass.error]; linarith only [hb]
  · let b := (1-q)/(1-cosine)
    have hb : b * (1-cosine) = 1-q := div_mul_cancel₀ _ (by linarith)
    have hs : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have ht : b ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    refine ⟨⟨1-b,b,0,0,sub_nonneg.mpr ht,hs,le_rfl,le_rfl,by ring⟩,?_,
        (min_le_of_right_le (min_le_right _ _)).trans ?_⟩
    · simp only [Mass.q]; linarith only [hb]
    · apply (div_le_iff₀ (by linarith)).mpr
      simp only [Mass.error]; linarith only [hb]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
