import RecognitionPhysics.Derivation.Quantum.QubitProbe

/-!
# A binary report of the bisector

The two axes have the same retained contrast. The lower bound holds
against all finite decoders, even though the joint witness needs
only a two-dimensional reference.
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

def stripe (k : Fin 2) (C : Q) (i : Fin 2) : Q := single k i 1 * C

theorem stripe_gram (k : Fin 2) (C : Q) :
    ∑ i, (stripe k C i)ᴴ * stripe k C i = Cᴴ * C := by
  have h : (∑ i, single i i (1 : ℂ) : Q) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [single]
  simp only [stripe,conjTranspose_mul,conjTranspose_single,star_one,Matrix.mul_assoc,
    ← Matrix.mul_assoc (single _ _ _),single_mul_single_same,one_mul,← Matrix.mul_sum,
    ← Matrix.sum_mul,h]

theorem stripe_report (k : Fin 2) (C X : Q) :
    ∑ i, stripe k C i * X * (stripe k C i)ᴴ =
      (Cᴴ*C*X).trace • (single k k (1 : ℂ) : Q) := by
  have he (i : Fin 2) : stripe k C i * X * (stripe k C i)ᴴ =
      single k k ((C * X * Cᴴ) i i) := by
    rw [stripe,conjTranspose_mul,conjTranspose_single,star_one,← Matrix.mul_assoc,
      Matrix.mul_assoc (single _ _ _),Matrix.mul_assoc (single _ _ _),single_mul_mul_single,
      one_mul,mul_one]
  rw [Matrix.mul_assoc Cᴴ,trace_mul_comm Cᴴ]
  simp only [he,Fin.sum_univ_two,trace,diag_apply]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [single]

def binary (C D : Q) (p : Bool × Fin 2) : Q :=
  if p.1 then stripe 0 C p.2 else stripe 1 D p.2

theorem binary_tp (C D : Q) (h : Cᴴ*C + Dᴴ*D = 1) :
    KrausTracePreserving (binary C D) := by
  simp only [KrausTracePreserving,Fintype.sum_prod_type,Fintype.sum_bool,
    binary,Bool.false_eq_true,↓reduceIte,stripe_gram,h]

theorem binary_report (C D X : Q) :
    krausReport (binary C D) X =
    (Cᴴ*C*X).trace • readout false + (Dᴴ*D*X).trace • other false := by
  have hp : readout false = single 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [readout,positiveProjection,qubitTests,
      qubitZ,single]
  have hn : other false = single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [other,negativeProjection,qubitTests,
      qubitZ,single]
  simp only [krausReport,Fintype.sum_prod_type,Fintype.sum_bool,binary,Bool.false_eq_true,
    ↓reduceIte,stripe_report,hp,hn]

def cosine : ℝ := Real.sqrt 2 / 2
def bisector : Q := cosine • (qubitZ + qubitX)
def plus : Q := positiveProjection bisector
def minus : Q := negativeProjection bisector

theorem cosine_pos : 0 < cosine := by unfold cosine; positivity

theorem cosine_sq : cosine * cosine = 1/2 := by
  unfold cosine
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem bisector_hermitian : bisector.IsHermitian := by
  change (cosine • (qubitTests false + qubitTests true))ᴴ = _
  rw [conjTranspose_smul,star_trivial,((qubitTests_hermitian false).add (qubitTests_hermitian true)).eq]
  rfl

theorem bisector_square : bisector * bisector = 1 := by
  have h : (qubitZ + qubitX) * (qubitZ + qubitX) = (1 : Q) + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qubitZ,qubitX,Matrix.mul_apply,Fin.sum_univ_two]
  rw [bisector, Matrix.smul_mul,Matrix.mul_smul,smul_smul,cosine_sq,h]
  module

theorem plus_sq : plus * plus = plus := positiveProjection_idempotent bisector_square
theorem minus_sq : minus * minus = minus := negativeProjection_idempotent bisector_square
theorem complementary : plus + minus = (1 : Q) := projections_add bisector

theorem plus_minus : plus * minus = 0 := by
  rw [show minus = 1 - plus by rw [← complementary,add_sub_cancel_left],
    Matrix.mul_sub,Matrix.mul_one,plus_sq,sub_self]

theorem minus_plus : minus * plus = 0 := by
  rw [show plus = 1 - minus by rw [← complementary,add_sub_cancel_right],
    Matrix.mul_sub,Matrix.mul_one,minus_sq,sub_self]

theorem plus_density : IsDensity plus := by
  refine ⟨projection_posSemidef (positiveProjection_hermitian bisector_hermitian) plus_sq,?_⟩
  norm_num [plus,positiveProjection,bisector,trace,Fin.sum_univ_two,qubitZ,qubitX]
  ring

theorem minus_density : IsDensity minus := by
  refine ⟨projection_posSemidef (negativeProjection_hermitian bisector_hermitian) minus_sq,?_⟩
  norm_num [minus,negativeProjection,bisector,trace,Fin.sum_univ_two,qubitZ,qubitX]
  ring

theorem test_trace (j : Bool) :
    (plus * qubitTests j).trace = (cosine : ℂ) := by
  cases j <;> norm_num [plus,positiveProjection,bisector,qubitTests,qubitZ,qubitX,
    trace,Fin.sum_univ_two,Matrix.mul_apply] <;> ring

theorem report_effect {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1) :
    IsBinaryEffect (η • plus) := by
  refine ⟨plus_density.1.smul hp,?_⟩
  rw [show (1 : Q) - η • plus = (1-η) • plus + minus by rw [← complementary]; module]
  exact ((plus_density.1.smul (sub_nonneg.mpr hu)).add minus_density.1)

def BinaryReport {A : Type} [Fintype A] (K : A → Q) (η : ℝ) : Prop :=
  ∀ X : Q, krausReport K X =
    (η • plus * X).trace • readout false + (((1 : Q) - η • plus) * X).trace • other false

theorem report_exists {η : ℝ} (hp : 0 ≤ η) (hu : η ≤ 1) :
    ∃ K : Bool × Fin 2 → Q, KrausTracePreserving K ∧ BinaryReport K η := by
  have hf := report_effect hp hu
  obtain ⟨C,hc⟩ : ∃ C : Q, η • plus = Cᴴ * C :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hf.1)
  obtain ⟨D,hd⟩ : ∃ D : Q, 1 - η • plus = Dᴴ * D :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hf.2)
  refine ⟨binary C D,binary_tp C D ?_,?_⟩
  · rw [← hc,← hd,add_sub_cancel]
  · intro X
    rw [binary_report,← hc,← hd]

variable {A : Type} [Fintype A] {K : A → Q} {η : ℝ}

theorem report_axes (h : BinaryReport K η) (j : Bool) :
    krausReport K (qubitTests j) = (η*cosine) • qubitZ := by
  have hz : (qubitTests j).trace = 0 := by
    cases j <;> norm_num [qubitTests,qubitZ,qubitX,trace,Fin.sum_univ_two]
  rw [h,Matrix.sub_mul,Matrix.one_mul,trace_sub,hz,Matrix.smul_mul,trace_smul,
      test_trace,zero_sub,neg_smul,← sub_eq_add_neg,← smul_sub]
  have he : readout false - other false = qubitZ := projections_sub (qubitTests false)
  rw [he,Complex.real_smul,← Complex.ofReal_mul]
  ext i k
  simp [Complex.real_smul]

theorem report_read (hk : KrausTracePreserving K) (h : BinaryReport K η) (j : Bool) :
    guessingSuccess K (readout j) (other j) (readout false) = (1+η*cosine)/2 := by
  have hr : readout false * qubitZ = readout false := by
    change readout false * qubitTests false = _
    unfold readout positiveProjection
    rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,tests_sharp.involution false,add_comm]
  rw [reading_formula _ hk,report_axes h,Matrix.mul_smul,hr,trace_smul,
    (readout_density false).2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]

theorem report_scores (hk : KrausTracePreserving K) (h : BinaryReport K η) (hp : 0 ≤ η)
    (j : Bool) (available : Set Q) (ha : readout false ∈ available) (a c : ℝ) :
    IsGreatest (orientedScores available a c K
      (projectorState (positiveProjection (qubitTests j)))
      (projectorState (negativeProjection (qubitTests j)))) (|c| * ((1 + η*cosine) / 2)) := by
  change IsGreatest (orientedScores available a c K
    (projectorState (readout j)) (projectorState (other j))) _
  simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul]
  constructor
  · refine ⟨readout false,ha,readout_effect false,?_⟩
    rw [orientedScore_eq,report_read hk h]
  · rintro _ ⟨F,_,hf,rfl⟩
    rw [orientedScore_eq,reading_formula _ hk,report_axes h,Matrix.mul_smul,trace_smul,
      Complex.smul_re,smul_eq_mul]
    have hv : (F * qubitZ).trace.re ≤ 1 := by
      have hm := (Complex.nonneg_iff.mp
        (trace_mul_posSemidef_nonneg hf.1 (other_density false).1)).1
      have hn := (Complex.nonneg_iff.mp
        (trace_mul_posSemidef_nonneg hf.2 (readout_density false).1)).1
      rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,(readout_density false).2,Complex.sub_re,
        Complex.one_re] at hn
      rw [show qubitZ = readout false - other false from
        (projections_sub (qubitTests false)).symm,Matrix.mul_sub,trace_sub,Complex.sub_re]
      linarith
    have hm := mul_le_mul_of_nonneg_left hv (mul_nonneg hp cosine_pos.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

def diagonal (x y : ℝ) : Q := x • plus + y • minus

theorem diagonal_positive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (diagonal x y).PosSemidef :=
  (plus_density.1.smul hx).add (minus_density.1.smul hy)

theorem diagonal_density {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    IsDensity (diagonal x (1-x)) := by
  refine ⟨diagonal_positive hx (sub_nonneg.mpr hu),?_⟩
  rw [diagonal,trace_add,trace_smul,trace_smul,plus_density.2,minus_density.2,
    ← add_smul,add_sub_cancel,one_smul]

theorem diagonal_mul (x y u v : ℝ) :
    diagonal x y * diagonal u v = diagonal (x*u) (y*v) := by
  simp only [diagonal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,plus_sq,minus_sq,plus_minus,minus_plus,smul_zero,zero_add,add_zero,mul_comm]

theorem diagonal_cap (x y a : ℝ) (hx : x ≤ a) (hy : y ≤ a) :
    (a • (1 : Q) - diagonal x y).PosSemidef := by
  rw [show a • (1 : Q) - diagonal x y = diagonal (a-x) (a-y) by
        rw [← complementary,diagonal,diagonal]; module]
  exact diagonal_positive (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)

def binaryLoss (η x : ℝ) := 1 - η*x^2 - max ((1-η)*x^2) ((1-x)^2)

theorem report_lower {B : Type} [Fintype B] [DecidableEq B] [DecidableEq A]
    (h : BinaryReport K η) (hp : 0 ≤ η)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    {R : B → Q} {t : ℝ} (hr : Recovers K R t) : binaryLoss η x ≤ t := by
  unfold binaryLoss
  apply binary_floor h (readout_density false) (other_density false)
    (diagonal_density hx hu) _ _ hr
  · rw [show η • plus = diagonal η 0 by simp [diagonal],diagonal_mul,diagonal_mul]
    exact diagonal_cap _ _ _ (by ring_nf; exact le_rfl) (by simp; positivity)
  · rw [show (1 : Q) - η • plus = diagonal (1-η) 1 by
          rw [← complementary,diagonal]; module,diagonal_mul,diagonal_mul]
    apply diagonal_cap
    · exact le_trans (by ring_nf; exact le_rfl) (le_max_left _ _)
    · exact le_trans (by ring_nf; exact le_rfl) (le_max_right _ _)

theorem binary_lower {D t η x : ℝ} (h : Budget D t)
    (he : |1-D| = η*cosine) (hp : 0 ≤ η) (hu : η ≤ 1) (hx : 0 ≤ x) (hy : x ≤ 1) :
    binaryLoss η x ≤ t := by
  obtain ⟨K,hk,hb⟩ := report_exists hp hu
  obtain ⟨B,fb,db,R,hr⟩ := budget_symmetric h hk
    (fun _ => readout_effect false) (η*cosine) (report_read hk hb) he
  exact report_lower hb hp hx hy hr

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise
