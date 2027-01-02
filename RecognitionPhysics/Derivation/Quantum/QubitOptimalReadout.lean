import RecognitionPhysics.Derivation.Quantum.QubitCompact

/-!
# Preservation of optimum readouts

Any readout on conditional blocks pulls back to a single ordinary
binary effect. Saturation of the summed score forces each individual
branch to attain its own maximum.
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

def bounded (q : ℝ) (K : A → Matrix O (Fin 2) ℂ) : Prop :=
  ∀ F, (∀ i, IsBinaryEffect (F i)) → score K F ≤ q

def boundedSum (q : ℝ) (L : J → A → Q) : Prop :=
  ∀ F : J → Bool → Q, (∀ j i, IsBinaryEffect (F j i)) → (∑ j, score (L j) (F j)) ≤ q

theorem split_bound {q : ℝ} {K : A → Matrix O (Fin 2) ℂ} (hk : bounded q K)
    {D : J → Matrix (Fin 2) O ℂ} (hd : KrausTracePreserving D) :
    boundedSum q (fun j a => D j * K a) := by
  intro F hf
  let G i := ∑ j, (D j)ᴴ * F j i * D j
  have hg (i : Bool) : IsBinaryEffect (G i) := by
    have h : 1 - G i = ∑ j, (D j)ᴴ * (1 - F j i) * D j := by
      simp only [G,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib]
      rw [show (∑ j, (D j)ᴴ * D j) = 1 from hd]
    refine ⟨posSemidef_sum _ (fun j _ => (hf j i).1.conjTranspose_mul_mul_same _),?_⟩
    rw [h]
    exact posSemidef_sum _ (fun j _ => (hf j i).2.conjTranspose_mul_mul_same _)
  have he (i : Bool) : (G i * krausReport K (qubitTests i)).trace =
      ∑ j, (F j i * krausReport (fun a => D j * K a) (qubitTests i)).trace := by
    simp only [G,Matrix.sum_mul,trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [krausReport,Matrix.mul_sum,trace_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hh := hk G hg
  simpa only [score,he,Complex.re_sum,← Finset.sum_div,Finset.sum_add_distrib] using hh

theorem individual_bound {q : ℝ} {L : J → Block} (hb : boundedSum q L)
    (F : J → Bool → Q) (hf : ∀ j i, IsBinaryEffect (F j i))
    (hq : q ≤ ∑ j, score (L j) (F j)) (j : J)
    (G : Bool → Q) (hg : ∀ i, IsBinaryEffect (G i)) :
    score (L j) G ≤ score (L j) (F j) := by
  classical
  let H i := if i=j then G else F i
  have hh (i k) : IsBinaryEffect (H i k) := by
    unfold H
    split
    · exact hg k
    · exact hf i k
  have h := (hb H hh).trans hq
  have he : (∑ i ∈ Finset.univ.erase j, score (L i) (H i)) =
      ∑ i ∈ Finset.univ.erase j, score (L i) (F i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show H i = F i from if_neg (Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),he,
    ← Finset.add_sum_erase Finset.univ (fun i => score (L i) (F i)) (Finset.mem_univ j),
    show H j = G from if_pos rfl] at h
  exact le_of_add_le_add_right h

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
