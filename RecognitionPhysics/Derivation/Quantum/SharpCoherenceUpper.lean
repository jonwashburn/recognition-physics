import RecognitionPhysics.Derivation.Quantum.SharpOverlap

/-! # A decoder for every finite retained reference -/

namespace RecognitionPhysics.Derivation.Quantum.SharpCoherence

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B]

variable [DecidableEq I] [DecidableEq O] [DecidableEq A] [DecidableEq B]
  {P : Matrix I I ℂ} {K : A → Matrix O I ℂ} {r : ℝ}

def rates (K : A → Matrix O I ℂ) : Set ℝ :=
  {t | ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (R : B → Matrix I O ℂ), Recovers K R t}

theorem isometry_left [Nonempty I] (V : Matrix O I ℂ) (hv : Vᴴ * V = 1) :
    FullRecoveryTarget (fun _ : Unit => V) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  apply trace_preserving_scalarGram_fullRecovery _ i
  · simpa [KrausTracePreserving] using hv
  · intro a b
    change Vᴴ * V = (Vᴴ * V) i i • (1 : Matrix I I ℂ)
    simp [hv]

def reflect (P : Matrix I I ℂ) (_ : Unit) := P - (1-P)

theorem reflect_tp (hP : P.IsHermitian) (hp : P * P = P) :
    KrausTracePreserving (reflect P) := by
  have h₁ : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h₂ : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  simp only [KrausTracePreserving,reflect,Fintype.sum_unique,conjTranspose_sub,
    conjTranspose_one,hP.eq]
  rw [Matrix.sub_mul,Matrix.mul_sub P,Matrix.mul_sub (1-P),hp,h₁,h₂,complement_square hp,
    sub_zero,zero_sub,sub_neg_eq_add,add_comm,sub_add_cancel]

theorem reflected (hP : P.IsHermitian) (r : ℝ) (X : Matrix I I ℂ) :
    reduced P r X = X + ((1-r)/2) • (krausReport (reflect P) X - X) := by
  rw [reduced,dephase_report hP]
  simp only [krausReport,reflect,Fintype.sum_unique,conjTranspose_sub,
    conjTranspose_one,hP.eq, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  module

omit [DecidableEq A] in
theorem decode [Nonempty I] (h : Form P K r) :
    ∃ (n : ℕ) (R : Fin n → Matrix I O ℂ), KrausTracePreserving R ∧
      ∀ X, krausReport R (krausReport K X) = reduced P r X := by
  obtain ⟨_,_,V,hv,hk⟩ := h
  obtain ⟨n,R,hr,hleft,_⟩ := isometry_left V hv
  refine ⟨n,R,hr,?_⟩
  intro X
  rw [hk]
  simpa only [krausReport,Fintype.sum_unique] using hleft (reduced P r X)

theorem reflected_reference (hP : P.IsHermitian) {R : B → Matrix I O ℂ}
    (he : ∀ X, krausReport R (krausReport K X) = reduced P r X)
    (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) =
      X + ((1-r)/2) • (krausReport (referenceKraus (reflect P) d) X - X) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have hf := reference_slice R d (krausReport (referenceKraus K d) X) u v
  rw [reference_slice K d X u v,he, reflected hP,← reference_slice] at hf
  exact congrFun (congrFun hf i) j


theorem achievable [Nonempty I] (hP : P.IsHermitian) (hp : P*P = P) (h : Form P K r) :
    (1-r)/2 ∈ rates K := by
  obtain ⟨n,R,hr,he⟩ := decode h
  refine ⟨Fin n,inferInstance,inferInstance,R,hr,?_⟩
  intro d X hx F hf
  let I₀ : Unit → Matrix (I × Fin d) (I × Fin d) ℂ := fun _ => 1
  have ht : KrausTracePreserving I₀ := by simp [KrausTracePreserving,I₀]
  have hi := effectProbability_bounds I₀ ht hx hf
  have hj := effectProbability_bounds _ (referenceKraus_complete _ (reflect_tp hP hp) d) hx hf
  unfold effectProbability at hi hj
  rw [show krausReport I₀ X = X by simp [krausReport,I₀]] at hi
  rw [reflected_reference hP he, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,
    trace_add,trace_smul,trace_sub,Complex.add_re,Complex.smul_re,Complex.sub_re,
    smul_eq_mul,add_sub_cancel_left,abs_mul]
  have ht₀ : 0 ≤ (1-r)/2 := by linarith [h.2.1]
  rw [abs_of_nonneg ht₀]
  exact mul_le_of_le_one_right ht₀ (abs_le.mpr ⟨by linarith only [hi.2,hj.1],
    by linarith only [hi.1,hj.2]⟩)

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
