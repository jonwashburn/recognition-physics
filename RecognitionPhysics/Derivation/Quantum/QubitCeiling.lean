import RecognitionPhysics.Derivation.Quantum.QubitFlags

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged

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

variable {F B : Type} [Fintype F] [DecidableEq F] [Fintype B] [DecidableEq B]

/-- Raising each weight in a branch to its maximum adds a completely
positive map. The resulting map forgets all information about the input. -/
def Mixture.excess (M : Mixture F) (z : F × Fin 4) :=
  Real.sqrt (M.p z.1 0 - M.p z.1 z.2) • (put z.1 * M.U z.1 z.2)

def Mixture.ceiling (M : Mixture F) : Out F :=
  ∑ f, M.p f 0 • (2 • (put f * (put f)ᴴ))

theorem Mixture.fill (M : Mixture F) (X : Q) :
    krausReport M.K X + krausReport M.excess X = X.trace • M.ceiling := by
  have h (f : F) (i : Fin 4) :
      M.excess (f,i) * X * (M.excess (f,i))ᴴ =
        (M.p f 0 - M.p f i) • (put f * turn (M.U f i) X * (put f)ᴴ) := by
    simp only [excess,turn,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Real.mul_self_sqrt (sub_nonneg.mpr ((M.sorted f).bounds i).2),
      conjTranspose_mul,Matrix.mul_assoc]
  rw [M.channel,krausReport,Fintype.sum_prod_type,← Finset.sum_add_distrib,
    ceiling,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [← Finset.sum_add_distrib]
  simp only [h,← add_smul,add_sub_cancel]
  rw [← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,twirl (M.unit f)]
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,mul_comm, ← smul_smul]
  rw [smul_comm X.trace (M.p f 0),two_smul,two_smul]

theorem Mixture.ceiling_trace (M : Mixture F) :
    M.ceiling.trace.re = 4 * M.rate := by
  simp only [ceiling,rate,trace_sum,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [trace_smul,two_smul,trace_add,trace_mul_comm,put_id]
  simp
  ring


theorem Mixture.fill_probe (M : Mixture F) (D : B → Matrix (Fin 2) (F × Fin 2) ℂ)
    (T : Q) :
    krausReport (referenceKraus D 2) (krausReport (referenceKraus M.K 2) (probe T)) +
      krausReport (referenceKraus D 2) (krausReport (referenceKraus M.excess 2) (probe T)) =
      krausReport D M.ceiling ⊗ₖ response T 1 := by
  have hsum (X Y : Out F) : krausReport D X + krausReport D Y = krausReport D (X + Y) := by
    simp only [krausReport,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  ext ⟨i,r⟩ ⟨j,s⟩
  have h := congrArg₂ (· + ·)
    (reference_slice D 2 (krausReport (referenceKraus M.K 2) (probe T)) r s)
    (reference_slice D 2 (krausReport (referenceKraus M.excess 2) (probe T)) r s)
  dsimp only at h
  rw [reference_slice M.K 2 (probe T) r s,reference_slice M.excess 2 (probe T) r s,
    hsum,M.fill,krausReport_smul] at h
  have ht := block_trace T 1 r s
  rw [one_mul] at ht
  rw [ht] at h
  simpa only [add_apply,smul_apply,smul_eq_mul,kroneckerMap_apply,mul_comm] using
    congrFun (congrFun h i) j

theorem half_probe :
    (cosine • (1 : Q)) * (cosine • (1 : Q))ᴴ = (1/2 : ℝ) • (1 : Q) := by
  rw [conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.smul_mul,
    Matrix.one_mul,smul_smul,cosine_sq]


/-- No decoder improves the guarantee. It suffices to test one maximally
entangled input with the event projecting onto that same state. -/
theorem Mixture.floor (M : Mixture F) {D : B → Matrix (Fin 2) (F × Fin 2) ℂ}
    {t : ℝ} (h : Recovers M.K D t) : 1 - M.rate ≤ t := by
  let T := cosine • (1 : Q)
  have ht : (T * Tᴴ).trace = 1 := by
    rw [half_probe,trace_smul]
    norm_num [Complex.real_smul]
  obtain ⟨hd,hf,hp⟩ := probe_pure T ht
  have hp' := (abs_le.mp (h.2 2 (probe T) hd (probe T) hf)).1
  rw [hp,hd.2,Complex.one_re] at hp'
  have hn := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hd.1
    (krausReport_completely_positive D 2
      (krausReport_completely_positive M.excess 2 hd.1)))).1
  have he := congrArg (fun X => (probe T * X).trace.re) (M.fill_probe D T)
  dsimp only at he
  rw [Matrix.mul_add,trace_add,Complex.add_re,probe_response,half_probe,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_smul,krausReport_trace D h.1,Complex.smul_re,Complex.smul_re,
    M.ceiling_trace,smul_eq_mul,smul_eq_mul] at he
  linarith only [he,hn,hp']

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
