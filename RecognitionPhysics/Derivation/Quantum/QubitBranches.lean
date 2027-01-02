import RecognitionPhysics.Derivation.Quantum.QubitThreshold
import RecognitionPhysics.Derivation.Quantum.QubitTangent

/-!
# Binary consequences of a limiting density

A decoder can read any binary effect and prepare a pair of qubit states.
This gives two simultaneous matrix bounds on the pulled-back effect.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

def pull (K : A → Matrix O (Fin 2) ℂ) (F : Matrix O O ℂ) : Q :=
  ∑ a, (K a)ᴴ * F * K a

omit [DecidableEq O] in
theorem pull_dual (K : A → Matrix O (Fin 2) ℂ) (F : Matrix O O ℂ) (X : Q) :
    (pull K F * X).trace = (F * krausReport K X).trace := by
  simp only [pull,krausReport,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_mul_comm (K a)ᴴ]
  simp only [Matrix.mul_assoc]

theorem pull_sub {K : A → Matrix O (Fin 2) ℂ} (hk : KrausTracePreserving K)
    (F : Matrix O O ℂ) : pull K (1-F) = 1 - pull K F := by
  simp only [pull,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [show ∑ a, (K a)ᴴ * K a = 1 from hk]

omit [DecidableEq O] in
theorem pull_pos (K : A → Matrix O (Fin 2) ℂ)
    {F : Matrix O O ℂ} (hf : F.PosSemidef) : (pull K F).PosSemidef :=
  posSemidef_sum _ (fun a _ => hf.conjTranspose_mul_mul_same (K a))

def branch (E : Q) (C : Matrix O O ℂ) (p : Fin 2 × O) : Matrix (Fin 2) O ℂ :=
  Eᴴ * single p.1 p.2 (1 : ℂ) * C

theorem branch_tp (E : Q) (C : Matrix O O ℂ) (he : (Eᴴ * E).trace = 1) :
    ∑ p, (branch E C p)ᴴ * branch E C p = Cᴴ * C := by
  have h (k : Fin 2) (o : O) :
      (branch E C (k,o))ᴴ * branch E C (k,o) =
        Cᴴ * (single o o ((E * Eᴴ) k k)) * C := by
    simp only [branch,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_single,star_one]
    rw [Matrix.mul_assoc Cᴴ,←Matrix.mul_assoc _ _ C,
      ←Matrix.mul_assoc _ Eᴴ, Matrix.mul_assoc (single o k (1:ℂ)) E,
      single_mul_mul_single,one_mul,mul_one,Matrix.mul_assoc Cᴴ]
  have hh : (∑ k, ∑ o : O, single o o ((E*Eᴴ) k k)) = (1 : Matrix O O ℂ) := by
    rw [trace_mul_comm] at he
    ext i j
    simp only [Matrix.sum_apply,Matrix.single,of_apply,ite_and]
    by_cases h : i = j
    · subst j
      simpa [trace] using he
    · simp [h]
  rw [Fintype.sum_prod_type]
  simp only [h,← Matrix.sum_mul,← Matrix.mul_sum,hh,Matrix.mul_one]

theorem branch_trace (E : Q) (C : Matrix O O ℂ)
    (K : Matrix O (Fin 2) ℂ) (T : Q) (i : Fin 2) (o : O) :
    (branch E C (i,o) * K * T).trace = (C * K * T * Eᴴ) o i := by
  simp only [branch,Matrix.mul_assoc]
  rw [trace_mul_comm Eᴴ]
  simp only [Matrix.mul_assoc]
  generalize C * (K * (T * Eᴴ)) = Y
  fin_cases i <;> simp [trace, Matrix.mul_apply, Matrix.single, ite_and]

theorem branch_value (E : Q) (C : Matrix O O ℂ) (K : A → Matrix O (Fin 2) ℂ)
    {T : Q} (ht : T.IsHermitian) :
    fidelity K (branch E C) T = (Eᴴ * E * (T * pull K (Cᴴ * C) * T)).trace.re := by
  have h (a : A) : ∑ i, ∑ o,
      (star (branch E C (i,o) * K a * T).trace * (branch E C (i,o) * K a * T).trace).re =
       (Eᴴ * E * (T * ((K a)ᴴ * (Cᴴ*C) * K a) * T)).trace.re := by
    let Y := C * K a * T * Eᴴ
    have he : (Yᴴ * Y).trace = (Eᴴ * E * (T * ((K a)ᴴ * (Cᴴ*C) * K a) * T)).trace := by
      simp only [Y,conjTranspose_mul,conjTranspose_conjTranspose,ht.eq,Matrix.mul_assoc]
      rw [trace_mul_comm Eᴴ]
      simp only [Matrix.mul_assoc]
    rw [← he]
    simp only [branch_trace]
    simp only [Y,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]
  unfold fidelity size
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [compose, Fintype.sum_prod_type, pull, Matrix.mul_sum, Matrix.sum_mul,trace_sum,Complex.re_sum,h]

theorem two_branches (K : A → Matrix O (Fin 2) ℂ)
    {F : Matrix O O ℂ} (hf : IsBinaryEffect F) {T E H : Q} (ht : T.IsHermitian)
    (he : IsDensity E) (hh : IsDensity H) :
    ∃ R : Bool × Fin 2 × O → Matrix (Fin 2) O ℂ, KrausTracePreserving R ∧
      fidelity K R T = (E * (T * pull K F * T)).trace.re +
        (H * (T * pull K (1-F) * T)).trace.re := by
  obtain ⟨C,rfl⟩ : ∃ C : Matrix O O ℂ, F = Cᴴ*C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf.1.nonneg
  obtain ⟨D,hd⟩ : ∃ D : Matrix O O ℂ, 1-Cᴴ*C = Dᴴ*D :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf.2.nonneg
  obtain ⟨M,rfl⟩ : ∃ M : Q, E = Mᴴ*M :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.1.nonneg
  obtain ⟨N,rfl⟩ : ∃ N : Q, H = Nᴴ*N :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.1.nonneg
  let R (p : Bool × Fin 2 × O) := if p.1 then branch M C p.2 else branch N D p.2
  refine ⟨R,?_,?_⟩
  · simp only [KrausTracePreserving,R,Fintype.sum_prod_type (α₁ := Bool),Fintype.sum_bool,
      Bool.false_eq_true,↓reduceIte,branch_tp M C he.2,branch_tp N D hh.2,← hd,add_sub_cancel]
  rw [hd,← branch_value M C K ht,←branch_value N D K ht]
  simp only [fidelity,size,compose,R,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,↓reduceIte]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
