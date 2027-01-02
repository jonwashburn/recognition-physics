import RecognitionPhysics.Derivation.Quantum.QubitFixed

/-!
# Realization of the fixed problem by twelve output coordinates

The classical labels occupy mutually orthogonal pairs of coordinates.
A decoder on the whole space restricts to a valid decoder on each pair.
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

abbrev Output := Label × Fin 2

def embed (i : Label) : Matrix Output (Fin 2) ℂ :=
  Matrix.of fun p a => if p.1 = i then (1:Q) p.2 a else 0

theorem embed_pair (i j : Label) :
    (embed i)ᴴ * embed j = if i=j then 1 else 0 := by
  ext a b
  by_cases h : i=j
  · subst j
    simp [embed,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,eq_comm]
  · simp [embed,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,h,Ne.symm h]

theorem embed_total : (∑ i, embed i * (embed i)ᴴ) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.sum_apply]
  by_cases h : i=j
  · subst j
    simp [embed,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  · simp [embed,Matrix.mul_apply,Matrix.one_apply,h,Ne.symm h]

theorem embed_same (i : Label) : (embed i)ᴴ * embed i = 1 := by rw [embed_pair,if_pos rfl]

def direct (L : Branches) : Label × Four → Matrix Output (Fin 2) ℂ :=
  fun p => embed p.1 * L p.1 p.2

def total (F : Label → Q) : Matrix Output Output ℂ := ∑ i, embed i * F i * (embed i)ᴴ

theorem direct_tp (L : Branches) (h : (∑ i, budget (L i)) = 1) :
    KrausTracePreserving (direct L) := by
  have hh (i : Label) (a : Four) :
      (embed i * L i a)ᴴ * (embed i * L i a) = (L i a)ᴴ * L i a := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (embed i)ᴴ,embed_same,Matrix.one_mul]
  unfold KrausTracePreserving direct
  rw [Fintype.sum_prod_type]
  simp only [hh]
  exact h

theorem total_effect {F : Label → Q} (hf : ∀ i, IsBinaryEffect (F i)) :
    IsBinaryEffect (total F) := by
  have h : 1 - total F = total (fun i => 1 - F i) := by
    simp only [total,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Finset.sum_sub_distrib,embed_total]
  refine ⟨posSemidef_sum _ (fun i _ => (hf i).1.mul_mul_conjTranspose_same _),?_⟩
  rw [h]
  exact posSemidef_sum _ (fun i _ => (hf i).2.mul_mul_conjTranspose_same _)

theorem total_embed (F : Label → Q) (i : Label) : total F * embed i = embed i * F i := by
  rw [total,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,embed_same,Matrix.mul_one]
  · intro j _ h
    rw [Matrix.mul_assoc,embed_pair,if_neg h,Matrix.mul_zero]
  · simp

theorem direct_score (L : Branches) (F : Readout) :
    score (direct L) (fun j => total (fun i => F i j)) = ∑ i, score (L i) (F i) := by
  have he (j : Bool) : (total (fun i => F i j) * krausReport (direct L) (qubitTests j)).trace =
      ∑ i, (F i j * krausReport (L i) (qubitTests j)).trace := by
    simp only [krausReport,direct,Fintype.sum_prod_type,Matrix.mul_sum,trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [conjTranspose_mul,←Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,total_embed]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc,embed_same,Matrix.mul_one]
  simp only [score,he,Complex.re_sum,← Finset.sum_div,Finset.sum_add_distrib]

theorem direct_restrict {R : B → Matrix (Fin 2) Output ℂ} (hR : KrausTracePreserving R)
    (i : Label) : KrausTracePreserving (fun b => R b * embed i) := by
  have he (b : B) : (R b * embed i)ᴴ * (R b * embed i) =
      (embed i)ᴴ * ((R b)ᴴ * R b) * embed i := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp only [KrausTracePreserving,he,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [show (∑ b, (R b)ᴴ * R b) = 1 from hR,Matrix.mul_one,embed_same]

theorem direct_fidelity (L : Branches) (R : B → Matrix (Fin 2) Output ℂ) (T : Q) :
    fidelity (direct L) R T = ∑ i, fidelity (L i) (fun b => R b * embed i) T := by
  simp only [fidelity,size,compose,direct,Fintype.sum_prod_type,Matrix.mul_assoc]
  rw [Finset.sum_comm]

theorem realize {q t : ℝ} {L : Branches} {F : Readout} {T : Q} (h : feasible q t L F T) :
    admissible q (direct L) ∧ t ≤ cost (direct L) := by
  obtain ⟨hm,hf,hq,ht,hu⟩ := h
  have hd := direct_tp L hm
  refine ⟨⟨hd,fun j => total (fun i => F i j),fun j => total_effect (fun i => hf i j),?_⟩,?_⟩
  · rw [← score_eq hd,direct_score]
    exact hq
  · obtain ⟨R,hr⟩ := (saddle hd).1
    have he := probe_floor hr ht
    rw [direct_fidelity] at he
    choose S hs using fun i => compress (fun b => R b * embed i)
    have hh : ∀ i, KrausTracePreserving (S i) :=
      fun i => (hs i).budget_eq.symm.trans (direct_restrict hr.1 i)
    have hj : (∑ i, fidelity (L i) (fun b => R b * embed i) T) =
        ∑ i, fidelity (L i) (S i) T :=
      Finset.sum_congr rfl fun i _ => (hs i).decoder (L i) T
    linarith only [(he.trans_eq hj).trans (hu S hh)]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
