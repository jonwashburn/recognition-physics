import RecognitionPhysics.Derivation.Quantum.QubitFrontier

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection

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

section Composition

variable {A B C I O P : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype I] [Fintype O] [Fintype P]

/-- First apply K, then E. -/
def compose (E : B → Matrix P O ℂ) (K : A → Matrix O I ℂ) :
    B × A → Matrix P I ℂ := fun u => E u.1 * K u.2

omit [Fintype P] in
theorem report_compose (E : B → Matrix P O ℂ) (K : A → Matrix O I ℂ)
    (X : Matrix I I ℂ) :
    krausReport (compose E K) X = krausReport E (krausReport K X) := by
  simp only [krausReport, compose, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

omit [Fintype A] [Fintype B] [Fintype I] [Fintype P] in
theorem reference_compose (E : B → Matrix P O ℂ) (K : A → Matrix O I ℂ) (d : ℕ) :
    referenceKraus (compose E K) d =
      compose (referenceKraus E d) (referenceKraus K d) := by
  funext u
  simp only [referenceKraus, compose, Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

variable [DecidableEq I] [DecidableEq O]

omit [Fintype I] in
theorem trace_preserving_compose {E : B → Matrix P O ℂ} {K : A → Matrix O I ℂ}
    (he : KrausTracePreserving E) (hk : KrausTracePreserving K) :
    KrausTracePreserving (compose E K) := by
  unfold KrausTracePreserving
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) hk
  intro a _
  calc
    _ = (K a)ᴴ * (∑ b, (E b)ᴴ * E b) * K a := by
      simp only [compose, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by rw [show (∑ b, (E b)ᴴ * E b) = 1 from he, Matrix.mul_one]

/-- Reuse any recovery for the degraded channel by including the degradation
in the decoder. The same decoder works for every finite reference. -/
theorem transport [DecidableEq P] {E : B → Matrix P O ℂ} {K : A → Matrix O I ℂ}
    {R : C → Matrix I P ℂ} {t : ℝ} (he : KrausTracePreserving E)
    (h : Recovers (compose E K) R t) : Recovers K (compose R E) t := by
  refine ⟨trace_preserving_compose h.1 he, ?_⟩
  intro d X hx F hf
  have hb := h.2 d X hx F hf
  rw [reference_compose, report_compose] at hb ⊢
  exact hb

end Composition

section Flag

variable {O : Type} [DecidableEq O] [Fintype O] {p : ℝ}

/-- Embed the original output in the surviving block. -/
def keep (O : Type) [DecidableEq O] : Matrix (Option O) O ℂ :=
  Matrix.of fun i j => if i = some j then 1 else 0

theorem keep_iso (O : Type) [DecidableEq O] [Fintype O] :
    (keep O)ᴴ * keep O = 1 := by
  ext i j
  simp [Matrix.mul_apply, keep, Matrix.one_apply, eq_comm]

/-- Postprocess any output. With probability p retain the state, otherwise
replace it by a fixed orthogonal flag. -/
def erase (O : Type) [DecidableEq O] (p : ℝ) : Option O → Matrix (Option O) O ℂ
  | none => Real.sqrt p • keep O
  | some i => Real.sqrt (1-p) • Matrix.single none i 1

theorem erase_tp (O : Type) [DecidableEq O] [Fintype O]
    (hp : 0 ≤ p) (hu : p ≤ 1) : KrausTracePreserving (erase O p) := by
  have hi : ∑ i : O, Matrix.single i i (1 : ℂ) = 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [Matrix.single, Matrix.one_apply]
    · intro b _ hbi
      exact Matrix.single_apply_of_row_ne hbi _ _ _
    · simp
  simp only [KrausTracePreserving, Fintype.sum_option, erase, conjTranspose_smul,
    star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hp,
    Real.mul_self_sqrt (sub_nonneg.mpr hu), keep_iso, conjTranspose_single, star_one,
    single_mul_single_same, one_mul, ← Finset.smul_sum, hi, ← add_smul, add_sub_cancel, one_smul]

theorem erase_report (hp : 0 ≤ p) (hu : p ≤ 1) (Y : Matrix O O ℂ) :
    krausReport (erase O p) Y =
      p • (keep O * Y * (keep O)ᴴ) +
      (1-p) • Matrix.single none none Y.trace := by
  simp only [krausReport, Fintype.sum_option, erase, conjTranspose_smul,
    star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hp,
    Real.mul_self_sqrt (sub_nonneg.mpr hu), conjTranspose_single, star_one,
    single_mul_mul_single, one_mul, mul_one, ← Finset.smul_sum]
  congr 2
  ext i j
  by_cases hi : i = none <;> by_cases hj : j = none <;>
    simp [Matrix.sum_apply, Matrix.single, hi, hj, Matrix.trace]

/-- Compression to the surviving block preserves binary effects, even
when the effect couples that block to the flag. -/
theorem compress {F : Matrix (Option O) (Option O) ℂ} (hf : IsBinaryEffect F) :
    IsBinaryEffect ((keep O)ᴴ * F * keep O) := by
  refine ⟨hf.1.conjTranspose_mul_mul_same _, ?_⟩
  have h := hf.2.conjTranspose_mul_mul_same (keep O)
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, keep_iso] at h

theorem extend {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    IsBinaryEffect (keep O * F * (keep O)ᴴ) := by
  refine ⟨hf.1.mul_mul_conjTranspose_same _, ?_⟩
  have h := hf.2.mul_mul_conjTranspose_same (keep O)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
  have hi : (1 - keep O * (keep O)ᴴ).PosSemidef := by
    have h' := posSemidef_self_mul_conjTranspose (1 - keep O * (keep O)ᴴ)
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc (keep O),
      ← Matrix.mul_assoc ((keep O)ᴴ), keep_iso, Matrix.one_mul, sub_self, sub_zero] at h'
    exact h'
  simpa only [sub_add_sub_cancel] using hi.add h

theorem compress_extend (F : Matrix O O ℂ) :
    (keep O)ᴴ * (keep O * F * (keep O)ᴴ) * keep O = F := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, keep_iso, Matrix.one_mul, Matrix.mul_assoc,
    keep_iso, Matrix.mul_one]

end Flag

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Reflection
