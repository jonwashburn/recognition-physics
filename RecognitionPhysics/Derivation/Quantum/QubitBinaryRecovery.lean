import RecognitionPhysics.Derivation.Quantum.QubitBisector

/-!
# Recovery of a binary report

Two density matrices can be prepared conditionally on the label.
A decomposition into Kraus operators certifies a reference-uniform
error bound in terms of the two correct probabilities.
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

theorem stripe_dual (k : Fin 2) (C X : Q) :
    ∑ i, (stripe k C i)ᴴ * X * stripe k C i = X k k • (Cᴴ*C) := by
  have he (i : Fin 2) : (stripe k C i)ᴴ * X * stripe k C i =
      X k k • ((stripe k C i)ᴴ * stripe k C i) := by
    rw [stripe,conjTranspose_mul,conjTranspose_single,star_one,
      Matrix.mul_assoc Cᴴ,Matrix.mul_assoc Cᴴ,← Matrix.mul_assoc (single i k 1 * X),single_mul_mul_single,
      one_mul,mul_one,Matrix.mul_assoc Cᴴ (single i k 1),← Matrix.mul_assoc (single i k 1),
      single_mul_single_same,one_mul]
    have hh : single i i (X k k) = X k k • (single i i 1 : Q) := by
      ext r s
      simp only [single,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      split <;> simp
    rw [hh,Matrix.smul_mul,Matrix.mul_smul]
  simp only [he,← Finset.smul_sum,stripe_gram]

def prepare (C D : Q) (p : Bool × Fin 2) : Q := (binary C D p)ᴴ

theorem prepare_tp (C D : Q) (hc : (Cᴴ*C).trace = 1) (hd : (Dᴴ*D).trace = 1) :
    KrausTracePreserving (prepare C D) := by
  have h (k : Fin 2) (Y : Q) :
      ∑ i, stripe k Y i * (stripe k Y i)ᴴ =
        (Yᴴ*Y).trace • (single k k 1 : Q) := by
    simpa only [Matrix.mul_one] using stripe_report k Y 1
  simp only [KrausTracePreserving,prepare,conjTranspose_conjTranspose,
    Fintype.sum_prod_type,Fintype.sum_bool,binary,Bool.false_eq_true,↓reduceIte,
    h,hc,hd,one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [single]

theorem prepare_report (C D X : Q) :
    krausReport (prepare C D) X = X 0 0 • (Cᴴ*C) + X 1 1 • (Dᴴ*D) := by
  simp only [krausReport,prepare,conjTranspose_conjTranspose,Fintype.sum_prod_type,
    Fintype.sum_bool,binary,Bool.false_eq_true,↓reduceIte,stripe_dual]

theorem rank_one {P : Q} (hp : P*P = P) (ht : P.trace = 1) (X : Q) :
    P * X * P = (P*X).trace • P := by
  have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
    have h := congrFun (congrFun hp 0) 0
    simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two] at ht h
    linear_combination P 0 0 * ht - h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trace,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination -X 1 1 * hd
  · linear_combination X 0 1 * hd
  · linear_combination X 1 0 * hd
  · linear_combination -X 0 0 * hd

theorem swap_axis : axis * plus * axisᴴ = minus ∧ axis * minus * axisᴴ = plus := by
  have hu : axis * axisᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.mul_apply,Fin.sum_univ_two]
  have ha (j : Bool) : axis * qubitTests j = -(qubitTests j * axis) := by
    cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      norm_num [qubitTests,qubitZ,qubitX,axis,Matrix.mul_apply,Fin.sum_univ_two]
  have hb : axis * bisector = -(bisector * axis) := by
    change axis * (cosine • (qubitTests false + qubitTests true)) =
      -((cosine • (qubitTests false + qubitTests true)) * axis)
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,ha,ha,← neg_add,
      smul_neg]
  simp only [plus,minus,positiveProjection,negativeProjection,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,mul_neg,Matrix.mul_one,hb,Matrix.add_mul,
    neg_mul,Matrix.mul_assoc bisector,hu,Matrix.mul_one,neg_neg,
    sub_eq_add_neg,and_self]

def branch (A B : ℝ) (X : Q) : Q :=
  (plus*X).trace • diagonal A (1-A) + (minus*X).trace • diagonal (1-B) B

theorem prepare_branch {η b : ℝ} {I : Type} [Fintype I] {K : I → Q} (hk : BinaryReport K η)
    {C D : Q} (hc : Cᴴ*C = plus) (hd : Dᴴ*D = diagonal b (1-b)) (X : Q) :
    krausReport (prepare C D) (krausReport K X) = branch (η + (1-η)*b) (1-b) X := by
  have h (a z : ℂ) : krausReport (prepare C D) (a • readout false + z • other false) =
      a • plus + z • diagonal b (1 - b) := by
    rw [prepare_report,hc,hd]
    norm_num [readout,other,positiveProjection,negativeProjection,qubitTests,qubitZ]
    module
  rw [hk,h,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,trace_smul,trace_sub]
  have hx : X.trace = (plus*X).trace + (minus*X).trace :=
    by rw [← trace_add,← Matrix.add_mul,complementary,Matrix.one_mul]
  rw [hx,trace_smul,Complex.real_smul]
  simp only [branch,diagonal,← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one]
  module

theorem branch_split (A B : ℝ) (X : Q) :
    branch A B X =
    A • (plus*X*plus) + B • (minus*X*minus) +
      (1-A) • ((axis*plus)*X*(axis*plus)ᴴ) +
      (1-B) • ((axis*minus)*X*(axis*minus)ᴴ) := by
  have ht {P : Q} (hd : IsDensity P) (hp : P*P=P) :
      axis*P*X*(axis*P)ᴴ = (P*X).trace • (axis*P*axisᴴ) := by
    rw [conjTranspose_mul,hd.1.isHermitian.eq,Matrix.mul_assoc axis,← Matrix.mul_assoc,
      Matrix.mul_assoc axis (P*X),rank_one hp hd.2,Matrix.mul_smul,Matrix.smul_mul]
  rw [ht plus_density plus_sq,ht minus_density minus_sq,swap_axis.1,swap_axis.2,
    rank_one plus_sq plus_density.2,rank_one minus_sq minus_density.2]
  simp only [branch,diagonal,← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem self_terms {A B : ℝ} (hs : 0 < A+B) (X : Q) :
    A • (plus*X*plus) + B • (minus*X*minus) =
      (A*B/(A+B)) • X + (A+B)⁻¹ • (diagonal A (-B) * X * (diagonal A (-B))ᴴ) := by
  have h : (A+B) • (A • (plus*X*plus) + B • (minus*X*minus)) =
      (A*B) • X + diagonal A (-B) * X * (diagonal A (-B))ᴴ := by
    conv => rhs; lhs; arg 2; rw [← Matrix.one_mul X,← Matrix.mul_one ((1:Q)*X),← complementary]
    simp only [diagonal,conjTranspose_add,conjTranspose_smul,star_trivial,
      plus_density.1.isHermitian.eq,minus_density.1.isHermitian.eq,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul]
    module
  apply_fun ((A+B)⁻¹ • ·) at h
  rw [inv_smul_smul₀ hs.ne',smul_add,smul_smul,mul_comm (A+B)⁻¹,← div_eq_mul_inv] at h
  exact h

def remainder (A B : ℝ) : Fin 3 → Q :=
  ![Real.sqrt ((A+B)⁻¹) • diagonal A (-B),
    Real.sqrt (1-A) • (axis*plus), Real.sqrt (1-B) • (axis*minus)]

theorem branch_identity {A B : ℝ} (hs : 0 < A+B) (ha : A ≤ 1) (hb : B ≤ 1) (X : Q) :
    branch A B X = (A*B/(A+B)) • X + krausReport (remainder A B) X := by
  have h (c : ℝ) (hc : 0 ≤ c) (M : Q) :
      (Real.sqrt c • M) * X * (Real.sqrt c • M)ᴴ = c • (M*X*Mᴴ) := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Real.mul_self_sqrt hc]
  rw [branch_split,self_terms hs,krausReport,Fin.sum_univ_three]
  change _ = _ + ((Real.sqrt ((A+B)⁻¹) • diagonal A (-B)) * X *
    (Real.sqrt ((A+B)⁻¹) • diagonal A (-B))ᴴ +
    (Real.sqrt (1-A) • (axis*plus)) * X * (Real.sqrt (1-A) • (axis*plus))ᴴ +
    (Real.sqrt (1-B) • (axis*minus)) * X * (Real.sqrt (1-B) • (axis*minus))ᴴ)
  rw [h _ (inv_nonneg.mpr hs.le),h _ (sub_nonneg.mpr ha),h _ (sub_nonneg.mpr hb)]
  abel

theorem identity_recovery {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {K : I → Q} {R : J → Q}
    (hk : KrausTracePreserving K) (hr : KrausTracePreserving R)
    (D : Fin 3 → Q) (c : ℝ)
    (he : ∀ X : Q, krausReport R (krausReport K X) = c • X + krausReport D X) :
    Recovers K R (1-c) := by
  refine ⟨hr,?_⟩
  intro d X hx
  have h : krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) =
      c • X + krausReport (referenceKraus D d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hz := reference_slice R d (krausReport (referenceKraus K d) X) r s
    rw [reference_slice K d X r s,he,← reference_slice D d X r s] at hz
    exact congrFun (congrFun hz i) j
  refine noisy_event (referenceKraus D d) _ _ hx ?_ _ ?_
  · rw [krausReport_trace _ (referenceKraus_complete _ hr d),krausReport_trace _
      (referenceKraus_complete _ hk d),hx.2]
  · rw [h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
    module

def decodeError (η b : ℝ) :=
  let A := η + (1-η)*b
  let B := 1-b
  1 - A*B/(A+B)

theorem decoder_exists {I : Type} [Fintype I] [DecidableEq I] {K : I → Q}
    (hk : KrausTracePreserving K) {η : ℝ} (h : BinaryReport K η) (hp : 0 ≤ η) (hq : η ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    ∃ R : Bool × Fin 2 → Q, Recovers K R (decodeError η b) := by
  have hy := diagonal_density hb hu
  obtain ⟨C,hc⟩ : ∃ C : Q, plus = Cᴴ*C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (Matrix.nonneg_iff_posSemidef.mpr plus_density.1)
  obtain ⟨D,hd⟩ : ∃ D : Q, diagonal b (1-b) = Dᴴ*D :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hy.1)
  have ht := prepare_tp C D (by rw [← hc,plus_density.2]) (by rw [← hd,hy.2])
  have hs : 0 < η + (1-η)*b + (1-b) := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hu)]
  refine ⟨prepare C D,identity_recovery hk ht
    (remainder (η + (1-η)*b) (1-b)) _ ?_⟩
  intro X
  rw [prepare_branch h hc.symm hd.symm,branch_identity hs (by nlinarith) (by linarith)]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise
