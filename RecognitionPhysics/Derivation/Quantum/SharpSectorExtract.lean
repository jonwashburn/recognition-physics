import RecognitionPhysics.Derivation.Quantum.SharpSectorScore

/-! # A binary effect supplies a decoder for every finite reference -/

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


variable [DecidableEq I] [DecidableEq O] [DecidableEq A]
  {P : Matrix I I ℂ} {K : A → Matrix O I ℂ}
  {u v : I → ℂ} {G : Matrix O O ℂ} {r : ℝ}

def Decodes (P : Matrix I I ℂ) (K : A → Matrix O I ℂ)
    (R : B → Matrix I O ℂ) (r : ℝ) : Prop :=
  KrausTracePreserving R ∧ ∀ X, krausReport R (krausReport K X) = reduced P r X

omit [DecidableEq A] in
theorem fin_decoder {R : B → Matrix I O ℂ} (h : Decodes P K R r) :
    ∃ n : ℕ, ∃ D : Fin n → Matrix I O ℂ, Decodes P K D r := by
  let e := (Fintype.equivFin B).symm
  refine ⟨_,fun i => R (e i),?_,?_⟩
  · exact (e.sum_comp (fun i => (R i)ᴴ * R i)).trans h.1
  · intro X
    exact (e.sum_comp (fun i => R i * krausReport K X * (R i)ᴴ)).trans (h.2 X)

omit [DecidableEq A] in
theorem mix_form (hP : P.IsHermitian) (hp : P * P = P)
    {a b : B × A → ℂ} (ha : Normalized a) (hb : Normalized b) :
    Form P (mix P a b) ‖overlap a b‖ := by
  refine form_of_factor hP hp (same_frame hP hp) ha hb ?_
  intro i
  rw [mix,hP.eq,(isHermitian_one.sub hP).eq,hp,complement_square hp]

/-- No optimality premise on the effect. Its guessing advantage lower
    bounds the coherence of an explicit attainable reduced channel. -/
theorem extract (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0)
    (h : Pair P u v) (ht : KrausTracePreserving K) (hk : SectorGram P K)
    (hg : IsBinaryEffect G) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      2 * guessingSuccess K (halfOuter (u+v)) (halfOuter (u-v)) G - 1 ≤ r ∧
      ∃ n : ℕ, ∃ D : Fin n → Matrix I O ℂ, Decodes P K D r := by
  obtain ⟨L,R,hl,hr,he⟩ := dilate hg
  letI := SharpCoherence.inhabited hn
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨S,hs,hw⟩ := postprocess i (mix_matches hP hp h hk hl hr)
  have hf := mix_form hP hp (coeff_normalized hl ht h.2.2.1)
    (coeff_normalized hr ht h.2.2.2)
  obtain ⟨n,D,hd,hd'⟩ := decode hf
  refine ⟨_,hf.1,hf.2.1,?_,fin_decoder (R := after D S) ⟨after_tp hd hs,?_⟩⟩
  · rw [score hP h ht hg he]
    exact Complex.re_le_norm _
  · intro X
    rw [after_report,hw,hd']


theorem Decodes.accuracy [DecidableEq B] {D : B → Matrix I O ℂ}
    (h : Decodes P K D r) (hP : P.IsHermitian) (hp : P * P = P) (hr : r ≤ 1) :
    Recovers K D ((1-r)/2) := by
  refine ⟨h.1,?_⟩
  intro d X hx F hf
  let J : Unit → Matrix (I × Fin d) (I × Fin d) ℂ := fun _ => 1
  have ht : KrausTracePreserving J := by simp [KrausTracePreserving,J]
  have ht₀ : 0 ≤ (1-r)/2 := by linarith only [hr]
  have hi := effectProbability_bounds J ht hx hf
  have hj := effectProbability_bounds _ (referenceKraus_complete _ (reflect_tp hP hp) d) hx hf
  unfold effectProbability at hi hj
  have hu : krausReport J X = X := by simp [J,krausReport]
  rw [hu] at hi
  rw [reflected_reference hP h.2, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,
    trace_add,trace_smul,trace_sub,Complex.add_re,Complex.smul_re,Complex.sub_re,
    smul_eq_mul,add_sub_cancel_left,abs_mul]
  rw [abs_of_nonneg ht₀]
  exact mul_le_of_le_one_right ht₀ (abs_le.mpr ⟨by linarith only [hi.2,hj.1],
    by linarith only [hi.1,hj.2]⟩)

omit [DecidableEq A] in
theorem Decodes.split {D : B → Matrix I O ℂ} (h : Decodes P K D r)
    (hP : P.IsHermitian) (hp : P * P = P) :
    Branches P K (fun i => P * D i) (fun i => (1-P) * D i) := by
  have hs (U : Matrix I I ℂ) (X : Matrix I I ℂ) :
      krausReport (after (fun i => U * D i) K) X = U * reduced P r X * Uᴴ := by
    rw [after_report,← h.2]
    simp only [krausReport,Matrix.mul_sum,Matrix.sum_mul,
      conjTranspose_mul,Matrix.mul_assoc]
  have hq := complement_square hp
  have hQ := isHermitian_one.sub hP
  have h₁ : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h₂ : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  refine ⟨?_,?_,?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.1
    simp only [conjTranspose_mul,hP.eq,hQ.eq,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P,← Matrix.mul_assoc (1-P) (1-P),hp,hq]
    rw [← Matrix.mul_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  · intro X
    rw [hs,hP.eq,reduced,dephase_report hP]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc P (P*X), ← Matrix.mul_assoc P ((1-P)*X),
      ← Matrix.mul_assoc P P,← Matrix.mul_assoc P (1-P),h₁,hp,Matrix.zero_mul,
      add_zero, Matrix.mul_assoc _ P P,← add_smul,sub_add_cancel,one_smul]
  · intro X
    rw [hs,hQ.eq,reduced,dephase_report hP]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc (1-P) ((1-P)*X), ← Matrix.mul_assoc (1-P) (P*X),
      ← Matrix.mul_assoc (1-P) (1-P),← Matrix.mul_assoc (1-P) P,h₂,hq,Matrix.zero_mul,
      zero_add, Matrix.mul_assoc _ (1-P) (1-P),← add_smul,sub_add_cancel,one_smul]

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
