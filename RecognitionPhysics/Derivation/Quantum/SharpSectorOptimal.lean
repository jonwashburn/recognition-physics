import RecognitionPhysics.Derivation.Quantum.SharpSectorExtract

/-! # Sharp minimum over all finite reference systems -/

namespace RecognitionPhysics.Derivation.Quantum.SectorRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCoherence ErasedDecision SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B C : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C]


variable [DecidableEq I] [DecidableEq O] [DecidableEq A] [DecidableEq B]
  {X Y P : Matrix I I ℂ} {K : A → Matrix O I ℂ} {R : B → Matrix I O ℂ}
  {u v : I → ℂ} {r s t : ℝ}

def pull (R : B → Matrix I O ℂ) (G : Matrix I I ℂ) :=
  ∑ b, (R b)ᴴ * G * R b

omit [DecidableEq I] [DecidableEq O] [DecidableEq B] [DecidableEq A] in
theorem pull_probability (R : B → Matrix I O ℂ) (G : Matrix I I ℂ)
    (K : A → Matrix O I ℂ) (X : Matrix I I ℂ) :
    effectProbability K X (pull R G) = effectProbability R (krausReport K X) G := by
  rw [effectProbability,pull,Matrix.sum_mul,trace_sum,effectProbability]
  change _ = (G * ∑ b, R b * krausReport K X * (R b)ᴴ).trace.re
  rw [Matrix.mul_sum,trace_sum]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq B] in
theorem pull_effect (hr : KrausTracePreserving R) {G : Matrix I I ℂ} (hg : IsBinaryEffect G) :
    IsBinaryEffect (pull R G) := by
  have hp (M : Matrix I I ℂ) (hm : M.PosSemidef) : (pull R M).PosSemidef :=
    Matrix.posSemidef_sum _ fun b _ => hm.conjTranspose_mul_mul_same (R b)
  refine ⟨hp G hg.1,?_⟩
  have he : pull R (1-G) = 1 - pull R G := by
    rw [pull,pull,← hr]
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [← he]
  exact hp _ hg.2

theorem score_floor (ht : KrausTracePreserving K) (h : Recovers K R t)
    (hx : Pure X) (hy : Pure Y) (hxy : X * Y = 0)
    (hs : IsGreatest (successes K X Y) s) : 1-s ≤ t := by
  obtain ⟨hp,hq,hu,hv⟩ := best_decision hx hxy
  have he : IsBinaryEffect X := ⟨hp,hq⟩
  have hl := (abs_le.mp (event_bound h ⟨hx.positive,hx.trace_one⟩ he)).1
  have hr := (abs_le.mp (event_bound h ⟨hy.positive,hy.trace_one⟩ he)).2
  rw [hu,Complex.one_re] at hl
  rw [hv,Complex.zero_re] at hr
  have hw : guessingSuccess K X Y (pull R X) ≤ s := hs.2
    ⟨_,pull_effect h.1 he,rfl⟩
  rw [guessingSuccess,effectProbability_complement K ht hy.trace_one,pull_probability,
    pull_probability] at hw
  linarith only [hl,hr,hw]

omit [DecidableEq A] in
theorem best_score (K : A → Matrix O I ℂ) (X Y : Matrix I I ℂ) :
    ∃ s : ℝ, IsGreatest (successes K X Y) s := by
  obtain ⟨F,hf,hm⟩ := exists_maximizing_effect K X Y
  refine ⟨_,⟨F,hf,rfl⟩,?_⟩
  rintro _ ⟨G,hg,rfl⟩
  exact hm G hg

theorem optimal (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0)
    (h : Pair P u v) (ht : KrausTracePreserving K) (hk : SectorGram P K)
    (hs : IsGreatest (successes K (halfOuter (u+v)) (halfOuter (u-v))) s) :
    IsLeast (rates K) (1-s) ∧
      (∃ n : ℕ, ∃ D : Fin n → Matrix I O ℂ, Decodes P K D (2*s-1) ∧ Recovers K D (1-s)) ∧
      (FullRecoveryTarget K ↔ s = 1) := by
  obtain ⟨hx,hy,hxy⟩ := h.pure hP
  obtain ⟨G,hg,hg'⟩ := hs.1
  obtain ⟨r,hr,hu,hl,n,D,hd⟩ := extract hP hp hn h ht hk hg
  rw [hg'] at hl
  have ha := hd.accuracy hP hp hu
  have hb := score_floor ht ha hx hy hxy hs
  have hc : r = 2*s-1 := by linarith only [hl,hb]
  rw [hc] at hd
  rw [show (1-r)/2 = 1-s by linarith only [hc]] at ha
  refine ⟨⟨⟨Fin n,inferInstance,inferInstance,D,ha⟩,?_⟩,⟨n,D,hd,ha⟩,?_⟩
  · rintro t ⟨B,fb,db,R,hh⟩
    exact score_floor ht hh hx hy hxy hs
  · constructor
    · rintro ⟨m,R,hm,_,he⟩
      have hz : Recovers K R 0 := by
        refine ⟨hm,?_⟩
        intro d Z _ W _
        rw [he,sub_self,abs_zero]
      linarith only [score_floor ht hz hx hy hxy hs,hc,hu]
    · intro he
      have hw (X) : krausReport D (krausReport K X) = X := by
        rw [hd.2,show 2*s-1=1 by linarith only [he]]
        simp [reduced]
      exact ⟨n,D,hd.1,hw,reference_leftInverse K D hw⟩

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
