import RecognitionPhysics.Derivation.Quantum.QubitOptimalReadout

/-!
# Saturated six-block compression

When the starting readouts attain the score, conic compression of the
branches preserves its upper bound against every alternative readout.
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

variable {J : Type} [Fintype J]

theorem make_saturated [Nonempty J] {q t : ℝ} (L : J → Block) (F : J → Bool → Q)
    (T : Q) (hm : (∑ j, budget (L j)) = 1) (hf : ∀ j i, IsBinaryEffect (F j i))
    (hq : q ≤ ∑ j, score (L j) (F j)) (ht : IsDensity T)
    (hu : ∀ R : J → Block, (∀ j, KrausTracePreserving (R j)) →
      (∑ j, fidelity (L j) (R j) T) ≤ 1 - t) :
    ∃ N H, feasible q t N H T ∧ (boundedSum q L → boundedSum q N) := by
  choose R hr hx using fun j => best_block (L j) T
  obtain ⟨f,w,hw,he⟩ := six_moments (fun j => moment (L j) (F j) (R j) T)
  let N i := scale (w i) (L (f i))
  have hv : (∑ i, moment (N i) (F (f i)) (R (f i)) T) =
      ∑ j, moment (L j) (F j) (R j) T := by
    simp only [N,scale_moment (hw _)]
    exact he
  refine ⟨N,fun i => F (f i),⟨?_,fun i => hf (f i),?_,ht,?_⟩,?_⟩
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

  · intro hb G hG
    have hh := congrFun hv 4
    simp only [Finset.sum_apply,moment] at hh
    refine le_trans ?_ (le_trans (le_of_eq hh) (hb F hf))
    apply Finset.sum_le_sum
    intro i _
    change score (N i) (G i) ≤ score (N i) (F (f i))
    unfold N
    rw [scale_score (hw i), scale_score (hw i)]
    exact mul_le_mul_of_nonneg_left
      (individual_bound hb F hf hq (f i) (G i) (hG i)) (hw i)

theorem reduce_saturated [DecidableEq A] {q : ℝ} {K : A → Matrix O (Fin 2) ℂ}
    (hk : admissible q K) :
    ∃ L F T, feasible q (cost K) L F T ∧ (bounded q K → boundedSum q L) := by
  obtain ⟨J,f,D,G,hd,hg,hq⟩ := split_channel hk
  let L j a := D j * K a
  have hm : (∑ j, budget (L j)) = 1 := budget_split hk.1 hd
  haveI : Nonempty J := by
    by_contra! h
    simp at hm
  obtain ⟨T,ht,hu⟩ := (saddle hk.1).2
  choose N hn using fun j => compress (L j)
  have he : (∑ j, budget (N j)) = 1 :=
    Eq.trans (Finset.sum_congr rfl fun j _ => (hn j).budget_eq.symm) hm
  have hb : q ≤ ∑ j, score (N j) (G j) := by
    refine hq.trans_eq (Finset.sum_congr rfl ?_)
    intro j _
    change score (L j) (G j) = _
    simp only [score,(hn j).report_eq]
  have hx : ∀ R : J → Block, (∀ j, KrausTracePreserving (R j)) →
      (∑ j, fidelity (N j) (R j) T) ≤ 1 - cost K := by
    intro R hr
    have he := hu _ (conditional_tp hd hr)
    rw [conditional_fidelity] at he
    refine le_trans (le_of_eq ?_) he
    exact Finset.sum_congr rfl fun j _ => ((hn j).channel (R j) T).symm
  obtain ⟨X,Y,hY,hy⟩ := make_saturated N G T he hg hb ht hx
  refine ⟨X,Y,T,hY,fun h => hy ?_⟩
  intro F hF
  refine le_trans (le_of_eq ?_) (split_bound h hd F hF)
  apply Finset.sum_congr rfl
  intro j _
  change score (N j) (F j) = score (L j) (F j)
  simp only [score,(hn j).report_eq]


end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
