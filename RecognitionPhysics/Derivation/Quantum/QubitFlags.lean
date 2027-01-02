import RecognitionPhysics.Derivation.Quantum.QubitMixture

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

variable {F : Type} [Fintype F] [DecidableEq F]

abbrev Out (F : Type) := Matrix (F × Fin 2) (F × Fin 2) ℂ

/-- The output includes a classical label. Within each label the unitaries
are orthogonal and the weights are listed in decreasing order. -/
structure Mixture (F : Type) [Fintype F] where
  U : F → Fin 4 → Q
  unit : ∀ f, Quartet (U f)
  p : F → Fin 4 → ℝ
  sorted : ∀ f, Sorted (p f)
  total : ∑ f, ∑ i, p f i = 1

def put (f : F) : Matrix (F × Fin 2) (Fin 2) ℂ :=
  fun x i => if x.1 = f then (1 : Q) x.2 i else 0

theorem pull_put (f g : F) :
    (put f)ᴴ * put g = if f = g then 1 else 0 := by
  ext i j
  by_cases he : f = g <;>
    simp [Matrix.mul_apply,put,Fintype.sum_prod_type,Matrix.one_apply,he,Ne.symm,eq_comm (a := j) (b := i)]

theorem put_id (f : F) : (put f)ᴴ * put f = 1 := by simp [pull_put]

theorem put_sum : ∑ f : F, put f * (put f)ᴴ = (1 : Out F) := by
  ext ⟨f,i⟩ ⟨g,j⟩
  by_cases he : f = g <;>
    simp [Matrix.sum_apply,Matrix.mul_apply,put,Matrix.one_apply,he,Ne.symm,eq_comm (a := j) (b := i)]

def Mixture.K (M : Mixture F) (z : F × Fin 4) : Matrix (F × Fin 2) (Fin 2) ℂ :=
  Real.sqrt (M.p z.1 z.2) • (put z.1 * M.U z.1 z.2)

def Mixture.R (M : Mixture F) (f : F) := (M.U f 0)ᴴ * (put f)ᴴ

theorem Mixture.tp (M : Mixture F) : KrausTracePreserving M.K := by
  have h (f : F) (i : Fin 4) : (M.K (f,i))ᴴ * M.K (f,i) = M.p f i • (1 : Q) := by
    have e : (put f * M.U f i)ᴴ * (put f * M.U f i) =
        (M.U f i)ᴴ * ((put f)ᴴ * put f) * M.U f i := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp only [K,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt ((M.sorted f).bounds i).1,e,put_id,Matrix.mul_one,(M.unit f).unitary]
  simp only [KrausTracePreserving,Fintype.sum_prod_type,h,← Finset.sum_smul,M.total,one_smul]

theorem Mixture.decode_tp (M : Mixture F) : KrausTracePreserving M.R := by
  have hi (f : F) : (M.R f)ᴴ * M.R f = put f * (put f)ᴴ := by
    have ht : (M.R f)ᴴ * M.R f = put f * (M.U f 0 * (M.U f 0)ᴴ) * (put f)ᴴ := by
      simp only [R,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [ht,flip ((M.unit f).unitary 0),Matrix.mul_one]
  simp only [KrausTracePreserving,hi,put_sum]

theorem Mixture.channel (M : Mixture F) (X : Q) :
    krausReport M.K X = ∑ f, ∑ i, M.p f i • (put f * turn (M.U f i) X * (put f)ᴴ) := by
  rw [krausReport,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun i _ => ?_))
  simp only [K,turn,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt ((M.sorted f).bounds i).1,conjTranspose_mul,Matrix.mul_assoc]

/-- Undo the leading unitary in each output block. -/
theorem Mixture.decoded (M : Mixture F) (X : Q) :
    krausReport M.R (krausReport M.K X) =
      ∑ f, ∑ i, M.p f i • turn ((M.U f 0)ᴴ * M.U f i) X := by
  rw [M.channel,krausReport]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_eq_single f]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : M.R f * put f = (M.U f 0)ᴴ := by rw [R, Matrix.mul_assoc,put_id,Matrix.mul_one]
    rw [Matrix.mul_assoc (put f),← Matrix.mul_assoc (M.R f),e,
      Matrix.mul_assoc,Matrix.mul_assoc,← conjTranspose_mul,e]
    simp only [turn,conjTranspose_mul,Matrix.mul_assoc]
  · intro g _ h
    have e : M.R f * put g = 0 := by rw [R, Matrix.mul_assoc,pull_put,if_neg h.symm,Matrix.mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_assoc (put g),← Matrix.mul_assoc (M.R f),e]
    simp
  · simp


def Mixture.residual (M : Mixture F) (z : F × Fin 4) : Q :=
  if z.2 = 0 then 0 else Real.sqrt (M.p z.1 z.2) • ((M.U z.1 0)ᴴ * M.U z.1 z.2)

def Mixture.rate (M : Mixture F) := ∑ f, M.p f 0

theorem Mixture.split (M : Mixture F) (X : Q) :
    krausReport M.R (krausReport M.K X) = M.rate • X + krausReport M.residual X := by
  have e (f : F) (i : Fin 4) :
      M.p f i • turn ((M.U f 0)ᴴ * M.U f i) X =
        (if i = 0 then M.p f 0 • X else 0) +
        M.residual (f,i) * X * (M.residual (f,i))ᴴ := by
    by_cases hi : i = 0
    · simp [hi,residual,turn,(M.unit f).unitary]
    · simp only [hi,if_false,residual,zero_add,conjTranspose_smul,star_trivial,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ((M.sorted f).bounds i).1,turn]
  rw [M.decoded,rate,krausReport,Fintype.sum_prod_type]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_smul]

theorem Mixture.recovery (M : Mixture F) : Recovers M.K M.R (1-M.rate) := by
  refine ⟨M.decode_tp,?_⟩
  intro d X hx
  have h : krausReport (referenceKraus M.R d) (krausReport (referenceKraus M.K d) X) =
      M.rate • X + krausReport (referenceKraus M.residual d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hz := reference_slice M.R d (krausReport (referenceKraus M.K d) X) r s
    rw [reference_slice M.K d X r s,M.split,← reference_slice M.residual d X r s] at hz
    exact congrFun (congrFun hz i) j
  refine noisy_event (referenceKraus M.residual d) _ _ hx ?_ _ ?_
  · rw [krausReport_trace _ (referenceKraus_complete _ M.decode_tp d),krausReport_trace _
      (referenceKraus_complete _ M.tp d),hx.2]
  · rw [h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
    module

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
