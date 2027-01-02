import RecognitionPhysics.Derivation.Quantum.QubitCenter

/-! # From the centered block matrix to a trace-preserving qubit decoder -/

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

variable {O : Type} [Fintype O] [DecidableEq O]

abbrev Blocks (O : Type) := Matrix (Fin 2 × O) (Fin 2 × O) ℂ
def piece (B : Blocks O) (i j : Fin 2) : Matrix O O ℂ :=
  fun x y => B (i,x) (j,y)

def rows (B : Blocks O) (k : Fin 2 × O) : Matrix (Fin 2) O ℂ :=
  fun i x => B k (i,x)

omit [Fintype O] in
theorem pieces (F G : Matrix O O ℂ) (a b : ℝ) (i j : Fin 2) :
    piece (chart F G a b) i j =
      (1/2:ℝ) • ((1 : Q) i j • (1 : Matrix O O ℂ) +
        cosine • (qubitZ i j • shift F a + qubitX i j • shift G b)) := by
  rw [chart, ← one_kronecker_one (α := ℂ) (m := Fin 2) (n := O)]
  ext x y
  simp only [piece,both,smul_apply,add_apply,kroneckerMap_apply,smul_eq_mul]

omit [DecidableEq O] in
theorem rows_entry (B : Blocks O) (X : Matrix O O ℂ) (i j : Fin 2) :
    (krausReport (rows B) X) i j = (piece (Bᴴ * B) j i * X).trace := by
  simp only [krausReport,rows,piece, Matrix.sum_apply,trace,diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem rows_tp {F G : Matrix O O ℂ} {a b : ℝ} {B : Blocks O}
    (he : Bᴴ*B = chart F G a b) : KrausTracePreserving (rows B) := by
  have h : ∑ i, (rows B i)ᴴ * rows B i =
      piece (Bᴴ * B) 0 0 + piece (Bᴴ * B) 1 1 := by
    ext x y
    simp only [piece, rows, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
      conjTranspose_apply, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [KrausTracePreserving, h, he, pieces, pieces]
  simp [qubitZ, qubitX]
  module

def target (F G : Matrix O O ℂ) (a b : ℝ) (X : Matrix O O ℂ) : Q :=
  (1/2:ℝ) • (X.trace • (1 : Q) +
    cosine • (((shift F a)*X).trace • qubitZ + ((shift G b)*X).trace • qubitX))

theorem rows_report {F G : Matrix O O ℂ} {a b : ℝ} {B : Blocks O}
    (he : Bᴴ*B = chart F G a b) (X : Matrix O O ℂ) :
    krausReport (rows B) X = target F G a b X := by
  ext i j
  rw [rows_entry,he,pieces]
  simp only [target, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul,
    trace_add, smul_apply, add_apply]
  fin_cases i <;> fin_cases j <;> simp [qubitZ,qubitX]


theorem mean_exists {Y F : Matrix O O ℂ} (hy : Y.PosSemidef)
    (ht : Y.trace = 2) (hf : IsBinaryEffect F) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (shift F a * Y).trace = 0 := by
  obtain ⟨hp,hr⟩ := Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.1 hy)
  have hu := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.2 hy)).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, ht, Complex.sub_re] at hu
  refine ⟨(F * Y).trace.re / 2, by positivity, ?_, ?_⟩
  · norm_num at hu
    linarith
  · rw [shift, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, ht]
    apply Complex.ext <;> simp
    linarith

theorem decoder_exists {Y F G : Matrix O O ℂ} (hy : Y.PosSemidef)
    (ht : Y.trace = 2) (hf : IsBinaryEffect F) (hg : IsBinaryEffect G) :
    ∃ (R : Fin 2 × O → Matrix (Fin 2) O ℂ) (a b : ℝ),
      KrausTracePreserving R ∧ krausReport R Y = 1 ∧
      ∀ X, krausReport R X = target F G a b X := by
  obtain ⟨a,ha,ha',hza⟩ := mean_exists hy ht hf
  obtain ⟨b,hb,hb',hzb⟩ := mean_exists hy ht hg
  obtain ⟨B,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (positive_chart hf hg ha ha' hb hb').nonneg
  have he' : Bᴴ * B = chart F G a b := he.symm
  refine ⟨rows B,a,b,rows_tp he', ?_, rows_report he'⟩
  rw [rows_report he',target,hza,hzb,ht,zero_smul,zero_smul,zero_add,smul_zero,add_zero,
    two_smul]
  module

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
