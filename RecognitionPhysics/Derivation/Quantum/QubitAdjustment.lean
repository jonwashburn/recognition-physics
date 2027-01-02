import RecognitionPhysics.Derivation.Quantum.QubitAlignment

/-! # Extracting the identity component on every finite reference -/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal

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

variable {A : Type} [Fintype A]

def leak (K : A → Q) (i : A) : Q := K i - (K i).trace • ((2:ℂ)⁻¹ • (1 : Q))

theorem split_term (U X : Q) :
    (U - U.trace • ((2:ℂ)⁻¹ • (1 : Q))) * X *
      (U - U.trace • ((2:ℂ)⁻¹ • (1 : Q)))ᴴ =
    U * X * Uᴴ - ((2:ℂ)⁻¹ • ((star U.trace • U) * X)) -
      ((2:ℂ)⁻¹ • (X * (star U.trace • U)ᴴ)) +
      ((4:ℂ)⁻¹ • ((star U.trace * U.trace) • X)) := by
  simp only [conjTranspose_sub, conjTranspose_smul, star_inv₀, star_ofNat, conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, star_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

theorem split_channel {K : A → Q}
    (hm : moment K = ((strength K : ℂ) / 2) • (1 : Q)) (X : Q) :
    krausReport K X = (strength K / 4) • X + krausReport (leak K) X := by
  have he : ∑ i, star (K i).trace * (K i).trace = (strength K : ℂ) := by
    simpa only [moment, trace_sum, trace_smul, smul_eq_mul] using moment_trace K
  unfold moment at hm
  simp only [krausReport, leak, split_term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.sum_smul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← conjTranspose_sum,
    hm, he]
  simp only [Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul, star_div₀, Complex.star_def,
    Complex.conj_ofReal, map_ofNat, conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
  rw [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  module

theorem adjusted_recovery [DecidableEq A] {K : A → Q} (ht : KrausTracePreserving K)
    (hu : krausReport K 1 = 1) :
    ∃ U ∈ unitary Q, Recovers K (fun _ : Unit => U) (1 - strength K / 4) := by
  obtain ⟨U,hU,hs,hm⟩ := alignment ht hu
  let R := fun _ : Unit => U
  have hr : KrausTracePreserving R := by
    simpa only [KrausTracePreserving, R, Fintype.sum_unique] using (show Uᴴ * U = 1 from hU.1)
  refine ⟨U,hU,hr,?_⟩
  intro d X hx F hf
  have eq (Y : Q) :
      krausReport R (krausReport K Y) = (strength (rotate U K) / 4) • Y +
        krausReport (leak (rotate U K)) Y := by
    rw [← split_channel hm]
    simp only [R, krausReport, rotate, Fintype.sum_unique, Matrix.mul_sum, Matrix.sum_mul,
      conjTranspose_mul, Matrix.mul_assoc]
  have h : krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) =
      (strength (rotate U K) / 4) • X + krausReport (referenceKraus (leak (rotate U K)) d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hz := reference_slice R d (krausReport (referenceKraus K d) X) r s
    rw [reference_slice K d X r s,eq,← reference_slice (leak (rotate U K)) d X r s] at hz
    exact congrFun (congrFun hz i) j
  apply le_trans _ (show 1 - strength (rotate U K) / 4 ≤ 1 - strength K / 4 by linarith)
  refine noisy_event (referenceKraus (leak (rotate U K)) d) _ _ hx ?_ _ ?_ F hf
  · rw [krausReport_trace _ (referenceKraus_complete _ hr d),
      krausReport_trace _ (referenceKraus_complete _ ht d),hx.2]
  · rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
    module

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
