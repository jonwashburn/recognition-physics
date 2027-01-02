import RecognitionPhysics.Derivation.Quantum.QubitDampingMarginal

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {q t : ℝ}

theorem probe_single (M L : Q) :
    (probe M * ((L ⊗ₖ (1 : Q)) * probe M * (L ⊗ₖ (1 : Q))ᴴ)).trace.re =
      sq (L * (M*Mᴴ)).trace := by
  let A := L ⊗ₖ (1 : Q)
  have hp : probe M * A * probe M = (probe M * A).trace • probe M := by
    unfold probe
    rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    ext i j
    simp [vecMulVec_apply,mul_left_comm]
  have ht : (probe M * A).trace = (L * (M*Mᴴ)).trace := by
    simp only [A,trace,diag_apply,Matrix.mul_apply,probe,vecMulVec_apply,Pi.star_apply,
      conjTranspose_apply,kroneckerMap_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
    norm_num [Matrix.one_apply]
    ring
  have hm : (probe M)ᴴ = probe M := (posSemidef_vecMulVec_self_star
    (fun p : Fin 2 × Fin 2 => M p.1 p.2)).isHermitian.eq
  have hs : (probe M * Aᴴ).trace = star (probe M * A).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hm,trace_mul_comm]
  change (probe M * (A * probe M * Aᴴ)).trace.re = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.smul_mul,trace_smul,hs,ht]
  rfl

variable {B : Type} [Fintype B] [DecidableEq B]

theorem probe_pair (M L K : Q) :
    (probe M * ((L ⊗ₖ (1 : Q)) *
      ((K ⊗ₖ (1 : Q)) * probe M * (K ⊗ₖ (1 : Q))ᴴ) * (L ⊗ₖ (1 : Q))ᴴ)).trace.re =
      sq (L*K * (M*Mᴴ)).trace := by
  rw [← Matrix.mul_assoc (L ⊗ₖ (1 : Q)),← Matrix.mul_assoc (L ⊗ₖ (1 : Q)),
    Matrix.mul_assoc _ (K ⊗ₖ (1 : Q))ᴴ,← conjTranspose_mul,
    ← mul_kronecker_mul,Matrix.one_mul,probe_single]

theorem response_bound (h : Cubic q t) {R : B → Q} (hr : KrausTracePreserving R)
    (M : Q) (hm : M*Mᴴ = marginal t) :
    (probe M * krausReport (referenceKraus R 2)
      (krausReport (referenceKraus (damp q) 2) (probe M))).trace.re ≤ 1-error t := by
  simp only [referenceKraus,Matrix.kronecker,krausReport,Matrix.mul_sum,Matrix.sum_mul,trace_sum,
    Complex.re_sum,probe_pair,hm]
  refine (Finset.sum_le_sum (fun b _ => local_bound h (R b))).trans ?_
  have ht (P : Q) : (∑ b, (R b * P * (R b)ᴴ).trace.re) = P.trace.re := by
    rw [← Complex.re_sum,← trace_sum,← krausReport_trace R hr P]
    rfl
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht,ht,
    ground_density.2,excited_density.2,Complex.one_re,mul_one,mul_one]
  exact h.total.le

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
