import RecognitionPhysics.Derivation.Quantum.QubitSplitting

/-!
# Four Kraus matrices suffice on every qubit block

Factor the Gram matrix of the four entry columns. This preserves the
trace budget, the action on every input and the entanglement fidelity
with any fixed preparation or subsequent qubit map.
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

abbrev Four := Fin 2 × Fin 2

def budget (L : A → Q) : Q := ∑ a, (L a)ᴴ * L a

def sameGram (L : A → Q) (N : B → Q) : Prop :=
  ∀ i j k l, (∑ a, star (L a i j) * L a k l) = ∑ b, star (N b i j) * N b k l

theorem compress (L : A → Q) : ∃ N : Four → Q, sameGram L N := by
  let V : Matrix A Four ℂ := Matrix.of (fun a p => L a p.1 p.2)
  obtain ⟨Y,hY⟩ : ∃ Y : Matrix Four Four ℂ, Vᴴ * V = Yᴴ * Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self V))
  refine ⟨fun b => Matrix.of (fun i j => Y b (i,j)),?_⟩
  intro i j k l
  simpa only [V,Matrix.mul_apply,conjTranspose_apply,of_apply] using
    congrArg (fun X : Matrix Four Four ℂ => X (i,j) (k,l)) hY

variable {L : A → Q} {N : B → Q}

theorem sameGram.budget_eq (h : sameGram L N) : budget L = budget N := by
  ext i j
  simp only [budget,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset B))]
  exact Finset.sum_congr rfl fun k _ => h k i k j

theorem sameGram.report_eq (h : sameGram L N) (X : Q) :
    krausReport L X = krausReport N X := by
  ext i j
  simp only [krausReport,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have hs (x y : ℂ) : x * X l k * star y = star y * x * X l k := by ring
  simp_rw [hs,←Finset.sum_mul,h j k i l]

theorem sameGram.size_eq (h : sameGram L N) (X : Q) :
    size (fun a => (L a * X).trace) = size (fun b => (N b * X).trace) := by
  unfold size
  rw [← Complex.re_sum,← Complex.re_sum]
  congr 1
  simp only [trace,diag_apply,Matrix.mul_apply,star_sum,star_mul',Finset.sum_mul,
    Finset.mul_sum]
  iterate 4
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
  have hs (x y u v : ℂ) : star x * star u * (y * v) = star x * y * (star u * v) := by ring
  simp_rw [hs,←Finset.sum_mul]
  congr 1
  apply h

theorem sameGram.channel (h : sameGram L N) {J : Type} [Fintype J] (R : J → Q) (T : Q) :
    fidelity L R T = fidelity N R T := by
  simp only [fidelity,size,compose,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have hr (X : Q) : (R j * X * T).trace = (X * (T * R j)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  simp_rw [hr]
  exact h.size_eq (T * R j)

theorem sameGram.decoder (h : sameGram L N) {J : Type} [Fintype J] (K : J → Q) (T : Q) :
    fidelity K L T = fidelity K N T := by
  simp only [fidelity,size,compose,Fintype.sum_prod_type,Matrix.mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => h.size_eq (K j * T)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
