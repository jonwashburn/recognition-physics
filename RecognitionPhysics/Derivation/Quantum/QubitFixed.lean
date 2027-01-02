import RecognitionPhysics.Derivation.Quantum.QubitMoments

/-!
# The fixed size extremal problem

One state, six qubit blocks, four Kraus matrices per block and two
binary effects per block suffice at every signal. The same state tests
all choices of conditional decoders.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

abbrev Label := Fin 6
abbrev Branches := Label → Block
abbrev Readout := Label → Bool → Q

def feasible (q t : ℝ) (L : Branches) (F : Readout) (T : Q) : Prop :=
  (∑ i, budget (L i)) = 1 ∧
  (∀ i j, IsBinaryEffect (F i j)) ∧ q ≤ ∑ i, score (L i) (F i) ∧
  IsDensity T ∧ ∀ R : Branches, (∀ i, KrausTracePreserving (R i)) →
    (∑ i, fidelity (L i) (R i) T) ≤ 1 - t

def test (q t : ℝ) : Prop := ∃ L F T, feasible q t L F T

variable {J : Type} [Fintype J]

theorem budget_split {K : A → Matrix O (Fin 2) ℂ} (hK : KrausTracePreserving K)
    {D : J → Matrix (Fin 2) O ℂ} (hd : KrausTracePreserving D) :
    (∑ j, budget (fun a => D j * K a)) = 1 := by
  unfold budget
  rw [Finset.sum_comm]
  have he (a : A) : (∑ j, (D j * K a)ᴴ * (D j * K a)) = (K a)ᴴ * K a := by
    have h (j : J) : (D j * K a)ᴴ * (D j * K a) = (K a)ᴴ * ((D j)ᴴ * D j) * K a := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp only [h,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [show (∑ j, (D j)ᴴ * D j) = 1 from hd,Matrix.mul_one]
  simp_rw [he]
  exact hK

omit [Fintype O] in
theorem conditional_tp {D : J → Matrix (Fin 2) O ℂ} (hd : KrausTracePreserving D)
    {R : J → Block} (hr : ∀ i, KrausTracePreserving (R i)) :
    KrausTracePreserving (fun p : J × Four => R p.1 p.2 * D p.1) := by
  unfold KrausTracePreserving
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ hd
  apply Finset.sum_congr rfl
  intro j _
  have h (a : Four) : (R j a * D j)ᴴ * (R j a * D j) =
      (D j)ᴴ * ((R j a)ᴴ * R j a) * D j := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [show (∑ a, (R j a)ᴴ * R j a) = 1 from hr j,Matrix.mul_one]

omit [DecidableEq O] in
theorem conditional_fidelity (K : A → Matrix O (Fin 2) ℂ)
    (D : J → Matrix (Fin 2) O ℂ) (R : J → Block) (T : Q) :
    fidelity K (fun p : J × Four => R p.1 p.2 * D p.1) T =
      ∑ j, fidelity (fun a => D j * K a) (R j) T := by
  simp only [fidelity,size,compose,Fintype.sum_prod_type,Matrix.mul_assoc]

theorem make_test [Nonempty J] {q t : ℝ} (L : J → Block) (F : J → Bool → Q)
    (T : Q) (hm : (∑ j, budget (L j)) = 1) (hf : ∀ j i, IsBinaryEffect (F j i))
    (hq : q ≤ ∑ j, score (L j) (F j)) (ht : IsDensity T)
    (hu : ∀ R : J → Block, (∀ j, KrausTracePreserving (R j)) →
      (∑ j, fidelity (L j) (R j) T) ≤ 1 - t) : test q t := by
  choose R hr hx using fun j => best_block (L j) T
  obtain ⟨f,w,hw,he⟩ := six_moments (fun j => moment (L j) (F j) (R j) T)
  let N i := scale (w i) (L (f i))
  have hv : (∑ i, moment (N i) (F (f i)) (R (f i)) T) =
      ∑ j, moment (L j) (F j) (R j) T := by
    simp only [N,scale_moment (hw _)]
    exact he
  refine ⟨N,fun i => F (f i),T,?_,fun i => hf (f i),?_,ht,?_⟩
  · rw [← hm,recover_budget N (fun i => F (f i)) (fun i => R (f i)) T,
      recover_budget L F R T]
    simp only [hv]
  · have hh := congrFun hv 4
    simp only [Finset.sum_apply,moment] at hh
    exact hq.trans_eq hh.symm
  · intro S hS
    have hh := congrFun hv 5
    simp only [Finset.sum_apply,moment] at hh
    refine le_trans ?_ (le_trans (le_of_eq hh) (hu R hr))
    apply Finset.sum_le_sum
    intro i _
    change fidelity (N i) (S i) T ≤ fidelity (N i) (R (f i)) T
    unfold N
    rw [scale_fidelity (hw i),scale_fidelity (hw i)]
    exact mul_le_mul_of_nonneg_left (hx (f i) Four inferInstance (S i) (hS i)) (hw i)

theorem test_of_channel [DecidableEq A] {q : ℝ} {K : A → Matrix O (Fin 2) ℂ}
    (hk : admissible q K) : test q (cost K) := by
  obtain ⟨J,f,D,G,hd,hg,hq⟩ := split_channel hk
  let L j a := D j * K a
  have hm : (∑ j, budget (L j)) = 1 := budget_split hk.1 hd
  haveI : Nonempty J := by
    by_contra! h
    simp at hm
  obtain ⟨T,ht,hu⟩ := (saddle hk.1).2
  choose N hn using fun j => compress (L j)
  apply make_test N G T _ hg _ ht
  · intro R hr
    have he := hu _ (conditional_tp hd hr)
    rw [conditional_fidelity] at he
    refine le_trans (le_of_eq ?_) he
    exact Finset.sum_congr rfl fun j _ => ((hn j).channel (R j) T).symm
  · exact Eq.trans (Finset.sum_congr rfl fun j _ => (hn j).budget_eq.symm) hm
  · refine hq.trans_eq (Finset.sum_congr rfl ?_)
    intro j _
    change score (L j) (G j) = _
    simp only [score,(hn j).report_eq]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
