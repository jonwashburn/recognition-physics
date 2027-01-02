import RecognitionPhysics.Derivation.Quantum.QubitPointwise

/-!
# Testing binary reports with a reference

The input and the test effect are the same pure joint state. Its first
marginal can be any prescribed qubit density matrix.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise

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

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def probe (M : Q) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  vecMulVec (fun p => M p.1 p.2) (star (fun p => M p.1 p.2))

theorem probe_trace (M : Q) : (probe M).trace = (M*Mᴴ).trace := by
  simp only [trace,diag_apply,probe,vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,
    conjTranspose_apply,Fintype.sum_prod_type]

theorem probe_pure (M : Q) (ht : (M*Mᴴ).trace = 1) :
    IsDensity (probe M) ∧ IsBinaryEffect (probe M) ∧ probe M * probe M = probe M := by
  have hp : (probe M).PosSemidef := posSemidef_vecMulVec_self_star _
  have ht' := (probe_trace M).trans ht
  have hs : probe M * probe M = probe M := by
    unfold probe at ht' ⊢
    rw [trace_vecMulVec,dotProduct_comm] at ht'
    rw [vecMulVec_mul_vecMulVec,ht',one_smul]
  refine ⟨⟨hp,ht'⟩,⟨hp,projection_posSemidef (isHermitian_one.sub hp.isHermitian) ?_⟩,hs⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hs,sub_self,sub_zero]

def response (M F : Q) : Q := (Mᴴ * F * M)ᵀ

theorem block_trace (M F : Q) (r s : Fin 2) :
    (F * (show Q from fun i j => probe M (i,r) (j,s))).trace = response M F r s := by
  simp only [response,trace,diag_apply,Matrix.mul_apply,probe,vecMulVec_apply,Pi.star_apply,
    transpose_apply,conjTranspose_apply,Fin.sum_univ_two]
  ring

theorem decoded_probe {K : A → Q} {F G E H : Q}
    (hk : ∀ X : Q, krausReport K X = (F*X).trace • E + (G*X).trace • H)
    (R : B → Q) (M : Q) :
    krausReport (referenceKraus R 2) (krausReport (referenceKraus K 2) (probe M)) =
      (krausReport R E) ⊗ₖ (response M F) + (krausReport R H) ⊗ₖ (response M G) := by
  have hsum (X Y : Q) : krausReport R (X + Y) = krausReport R X + krausReport R Y := by
    simp only [krausReport,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  ext ⟨i,r⟩ ⟨j,s⟩
  have he := reference_slice R 2 (krausReport (referenceKraus K 2) (probe M)) r s
  rw [reference_slice K 2 (probe M) r s,hk,block_trace,block_trace,hsum,
    krausReport_smul,krausReport_smul] at he
  have he' := congrFun (congrFun he i) j
  simpa only [add_apply,smul_apply,smul_eq_mul,kroneckerMap_apply,mul_comm] using he'

set_option maxHeartbeats 500000 in
theorem probe_response (M Y F : Q) :
    (probe M * (Y ⊗ₖ response M F)).trace =
    (Y * ((M*Mᴴ) * F * (M*Mᴴ))).trace := by
  have h (Z : Q) : (probe M * (Y ⊗ₖ Zᵀ)).trace = (Mᴴ * Y * M * Z).trace := by
    simp only [trace,diag_apply,Matrix.mul_apply,probe,vecMulVec_apply,Pi.star_apply,
      transpose_apply,conjTranspose_apply,kroneckerMap_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  rw [response,h]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Mᴴ]
  simp only [Matrix.mul_assoc]

theorem branch_bound (R : B → Q) (hr : KrausTracePreserving R)
    {E : Q} (hE : IsDensity E) {T : Q} {a : ℝ} (h : (a • (1 : Q) - T).PosSemidef) :
    (krausReport R E * T).trace.re ≤ a := by
  have hm := effectProbability_nonneg R hE.1 h
  rw [effectProbability,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,
    krausReport_trace _ hr,hE.2,Complex.sub_re,Complex.smul_re,Complex.one_re,smul_eq_mul,
    mul_one,trace_mul_comm T] at hm
  exact sub_nonneg.mp hm

/-- A bound on every decoder of a channel reporting a binary measurement.
The scalar bounds concern two matrices on the input alone. -/
theorem binary_floor {K : A → Q} {F G E H : Q}
    (hk : ∀ X : Q, krausReport K X = (F*X).trace • E + (G*X).trace • H)
    (hE : IsDensity E) (hH : IsDensity H)
    {T : Q} (ht : IsDensity T) {a b : ℝ}
    (ha : (a • (1 : Q) - T * F * T).PosSemidef)
    (hb : (b • (1 : Q) - T * G * T).PosSemidef)
    {R : B → Q} {t : ℝ} (hr : Recovers K R t) :
    1 - a - b ≤ t := by
  obtain ⟨M,hm⟩ : ∃ M : Q, T = Mᴴ * M :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr ht.1)
  have he : Mᴴ * (Mᴴ)ᴴ = T := by rw [conjTranspose_conjTranspose,← hm]
  obtain ⟨hd,hf,hp⟩ := probe_pure Mᴴ (by rw [he,ht.2])
  have hh := hr.2 2 (probe Mᴴ) hd (probe Mᴴ) hf
  rw [decoded_probe hk,Matrix.mul_add,trace_add,probe_response,probe_response,he,hp,hd.2,
    Complex.one_re,Complex.add_re] at hh
  linarith only [(abs_le.mp hh).1,branch_bound R hr.1 hE ha,branch_bound R hr.1 hH hb]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise
