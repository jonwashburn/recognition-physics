import RecognitionPhysics.Derivation.Quantum.QubitSeparator

/-!
# A positive separator

Postcomposition by a contraction preserves the attainable cross block.
Consequently a strict separator of a scalar identity can be taken to be
a qubit density matrix.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

theorem coiso (U : Q) (hu : Uᴴ * U * (Uᴴ * U) = Uᴴ * U) :
    U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
  let P := Uᴴ * U
  have he : U * (1-P) = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ]
    rw [show Uᴴ * U * (1-P) = 0 by rw [Matrix.mul_sub,Matrix.mul_one];exact sub_eq_zero.mpr hu.symm,
      Matrix.mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at he
  rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ,← he]

def post (U : Q) (b : Bool) : Q := if b then Uᴴ else 1 - U * Uᴴ

theorem post_tp (U : Q) (hu : Uᴴ * U * (Uᴴ * U) = Uᴴ * U) :
    KrausTracePreserving (post U) := by
  simp only [KrausTracePreserving, Fintype.sum_bool, post, if_true, Bool.false_eq_true,
    if_false,conjTranspose_conjTranspose,conjTranspose_sub,conjTranspose_one,
    conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one, coiso U hu]
  abel

theorem post_mem {K : A → Matrix O (Fin 2) ℂ} {X : Q} (hx : X ∈ body K)
    (U : Q) (hu : Uᴴ * U * (Uᴴ * U) = Uᴴ * U) : Uᴴ * X ∈ body K := by
  classical
  obtain ⟨R,c,hr,hc,rfl⟩ := realize hx
  let d (p : (Bool × Slots A O) × A) := if p.1.1 then c (p.1.2,p.2) else 0
  have hd : size d = size c := by
    simp [size,d,Fintype.sum_prod_type]
  have he : part (compose (compose (post U) R) K) d = Uᴴ * part (compose R K) c := by
    simp [part, d, compose, Fintype.sum_prod_type, Matrix.mul_add, Matrix.mul_sum,
      Matrix.mul_assoc,post]
  rw [← he]
  exact part_mem K (trace_preserving_compose (post_tp U hu) hr) (hd.le.trans hc)

theorem polar_trace (U W : Q) (hp : (U * W).PosSemidef) (hu : Uᴴ * U * W = W) :
    W.trace.re ≤ (U * W).trace.re := by
  have h := hp.mul_mul_conjTranspose_same (1-Uᴴ)
  have h' := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have he : Wᴴ = U * W * U := by
    have hh : Uᴴ * (U * W) = W := (Matrix.mul_assoc _ _ _).symm.trans hu
    have hh' := congrArg Matrix.conjTranspose hh.symm
    rwa [conjTranspose_mul,hp.isHermitian.eq,conjTranspose_conjTranspose] at hh'
  have hh : Uᴴ * (U * W) = W := (Matrix.mul_assoc _ _ _).symm.trans hu
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_conjTranspose,Matrix.sub_mul,
    Matrix.one_mul,hh,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← he,
    trace_sub,trace_sub,trace_sub,trace_conjTranspose,trace_mul_comm W] at h'
  simp only [Complex.sub_re,Complex.star_def,Complex.conj_re] at h'
  linarith

theorem density_separates (K : A → Matrix O (Fin 2) ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hz : r • (1 : Q) ∉ body K) :
    ∃ T : Q, IsDensity T ∧ ∀ X ∈ body K, (X * T).trace.re < r := by
  obtain ⟨W,hw⟩ := separate K _ hz
  have hz' := hw 0 (zero_mem K)
  simp only [evaluate,Matrix.mul_zero,trace_zero,Complex.zero_re,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_conjTranspose,Complex.smul_re,smul_eq_mul,Complex.star_def,Complex.conj_re]
    at hz'
  have ht : 0 < W.trace.re := pos_of_mul_pos_right hz' hr
  obtain ⟨U,hp,hu,hv⟩ := polar_decoder W
  have hm := polar_trace U W hp hu
  have ht' := ht.trans_le hm
  let t := (U*W).trace.re
  have htℂ : (U*W).trace = (t : ℂ) :=
    Complex.ext rfl ((Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)
  refine ⟨t⁻¹ • (U*W),⟨hp.smul (inv_nonneg.mpr ht'.le),?_⟩,?_⟩
  · rw [trace_smul,htℂ,Complex.real_smul,←Complex.ofReal_mul,
      inv_mul_cancel₀ (show t ≠ 0 from ht'.ne'),Complex.ofReal_one]
  intro X hx
  have hy := hw _ (post_mem hx U hv)
  have he : Wᴴ * Uᴴ = U * W := (conjTranspose_mul _ _).symm.trans hp.isHermitian.eq
  rw [evaluate,←Matrix.mul_assoc,he,trace_mul_comm,evaluate,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_conjTranspose,Complex.smul_re,smul_eq_mul,Complex.star_def,Complex.conj_re]
    at hy
  rw [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  apply (inv_mul_lt_iff₀ ht').mpr
  exact hy.trans_le ((mul_le_mul_of_nonneg_left hm hr).trans_eq (mul_comm _ _))

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
