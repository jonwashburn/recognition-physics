import RecognitionPhysics.Derivation.Quantum.SharpRate

namespace RecognitionPhysics.Derivation.Quantum.QubitConstant

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate Matrix
open scoped Kronecker
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

theorem tests_sharp : Sharp qubitTests :=
  ⟨qubitTests_hermitian, qubitTests_involution, qubitTests_positive_nonzero,
    qubitTests_negative_nonzero⟩

theorem rank_one (j : Bool) : weight (qubitTests j) = 1 := by
  cases j <;> norm_num [weight, positiveProjection, negativeProjection, qubitTests,
    qubitX, qubitZ, Matrix.trace, Fin.sum_univ_two]

private theorem entries (X : Q) :
    energy X = (star (X 0 0) * X 0 0).re + (star (X 1 0) * X 1 0).re +
      ((star (X 0 1) * X 0 1).re + (star (X 1 1) * X 1 1).re) := by
  simp only [energy, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_two, Complex.add_re]

private theorem traceless {X : Q} (hx : X.trace = 0) : X 1 1 = -X 0 0 := by
  simp only [Matrix.trace, diag_apply, Fin.sum_univ_two] at hx
  exact eq_neg_of_add_eq_zero_right hx

private theorem comm_z (X : Q) :
    positiveProjection (qubitTests false) * X - X * positiveProjection (qubitTests false) =
      !![0, X 0 1; -(X 1 0), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    <;> norm_num [positiveProjection, qubitTests, qubitZ]

private theorem comm_x (X : Q) (hx : X.trace = 0) :
    positiveProjection (qubitTests true) * X - X * positiveProjection (qubitTests true) =
      !![(X 1 0 - X 0 1) / 2, -X 0 0; X 0 0, (X 0 1 - X 1 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    <;> norm_num [positiveProjection, qubitTests, qubitX, traceless hx] <;> ring


/-- The sum of squared commutators with the two rank-one projections
dominates the squared Hilbert-Schmidt norm on traceless matrices. -/
theorem gap_one : Gap qubitTests 1 := by
  intro X hx
  rw [one_mul, penalty, Fintype.sum_bool, comm_z, comm_x _ hx, entries, entries, entries]
  simp [traceless hx]
  linarith only [sq_nonneg ((X 1 0).re - (X 0 1).re),
    sq_nonneg ((X 1 0).im - (X 0 1).im)]

private theorem pair_identity (D : Q) (ht : D.trace = 0) :
    Dᴴ * D + D * Dᴴ = (Dᴴ * D).trace • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, traceless ht] <;> ring

omit [Fintype A] [DecidableEq A] in
private theorem deviation_pair (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (hb : B.IsHermitian)
    (z : A × A) : deviations B z.swap = (deviations B z)ᴴ := by
  have he : blocks B z.swap = (blocks B z)ᴴ := by
    ext i j
    exact congrArg (fun M : Matrix (A × Fin 2) (A × Fin 2) ℂ => M (z.2,i) (z.1,j)) hb.eq.symm
  simp [deviations, SharpRate.residual, he, trace_conjTranspose]

omit [Fintype A] [DecidableEq A] in
private theorem deviation_trace (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (z : A × A) :
    (deviations B z).trace = 0 := by
  simp only [deviations, SharpRate.residual, trace_sub, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin]
  push_cast
  ring


theorem gap_optimal {κ : ℝ} (h : Gap qubitTests κ) : κ ≤ 1 := by
  have ht : qubitZ.trace = 0 := by simp [qubitZ, Matrix.trace, Fin.sum_univ_two]
  have he := h _ ht
  rw [penalty, Fintype.sum_bool, comm_x _ ht, comm_z, entries, entries, entries] at he
  norm_num [qubitZ] at he
  linarith

omit [DecidableEq A] in
theorem paired_gram (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (hb : B.IsHermitian) :
    gram (deviations B) + gram (deviations B) = residualMass B • (1 : Q) := by
  let D := deviations B
  have ht (z : A × A) : (D z)ᴴ * D z + (D z.swap)ᴴ * D z.swap =
      ((D z)ᴴ * D z).trace.re • (1 : Q) := by
    have hs : D z.swap = (D z)ᴴ := deviation_pair B hb z
    rw [hs, conjTranspose_conjTranspose, pair_identity _ (deviation_trace B z)]
    have hi := (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self (D z)).trace_nonneg).2.symm
    have h : (((D z)ᴴ * D z).trace.re : ℂ) = ((D z)ᴴ * D z).trace := by
      exact Complex.ext rfl (by simpa using hi.symm)
    rw [← h]
    simp
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => ht z)
  have hs : ∑ z : A × A, (D z.swap)ᴴ * D z.swap = ∑ z, (D z)ᴴ * D z :=
    Equiv.sum_comp (Equiv.prodComm A A) (fun z => (D z)ᴴ * D z)
  rw [Finset.sum_add_distrib, hs, ← Finset.sum_smul] at he
  simpa only [SharpRate.gram, D, residualMass, energy, Fintype.sum_prod_type, blocks, deviations] using he

omit [DecidableEq A] in
private theorem paired_reference (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (hb : B.IsHermitian)
    (d : ℕ) :
    let G := gram (referenceKraus (deviations B) d)
    G + G = residualMass B • 1 := by
  have hr (D : A × A → Q) :
      gram (referenceKraus D d) = gram D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [SharpRate.gram, referenceKraus, Matrix.kronecker, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  dsimp only
  rw [hr, ← Matrix.add_kronecker, paired_gram _ hb, Matrix.smul_kronecker,
    Matrix.one_kronecker_one]


omit [DecidableEq A] in
private theorem scalar_variation (D : A → Matrix O O ℂ) (g : ℝ)
    (hg : SharpRate.gram D + SharpRate.gram D = g • 1)
    (X Y : Matrix O O ℂ) (hx : IsDensity X) (hy : Y.trace = 1)
    (he : Y + Y - X - X = krausReport D X + krausReport D X -
      SharpRate.gram D * X - X * SharpRate.gram D)
    (F : Matrix O O ℂ) (hf : IsBinaryEffect F) :
    |(F * Y).trace.re - (F * X).trace.re| ≤ g / 2 := by
  have hs : SharpRate.gram D = (g / 2) • (1 : Matrix O O ℂ) := by
    apply_fun (fun M : Matrix O O ℂ => (2 : ℝ)⁻¹ • M) at hg
    simpa only [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul, inv_mul_eq_div] using hg
  have hn : 0 ≤ g / 2 := by
    have hp := (Complex.nonneg_iff.mp (krausReport_posSemidef D hx.1).trace_nonneg).1
    have h := congrArg (fun M : Matrix O O ℂ => M.trace.re) he
    simp only [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, trace_sub,
      trace_add, trace_smul, Complex.smul_re, hy, hx.2, Complex.sub_re, Complex.add_re,
      Complex.one_re, smul_eq_mul] at h
    linarith only [hp,h]
  have lo (E : Matrix O O ℂ) (hE : IsBinaryEffect E) :
      -g / 2 ≤ (E * Y).trace.re - (E * X).trace.re := by
    have h := congrArg (fun M : Matrix O O ℂ => (E * M).trace.re) he
    simp only [hs, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_add, trace_smul, Complex.smul_re,
      Complex.sub_re, Complex.add_re, smul_eq_mul] at h
    have hp := effectProbability_nonneg D hx.1 hE.1
    unfold effectProbability at hp
    have hu := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hE.2 hx.1)).1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hx.2, Complex.sub_re, Complex.one_re] at hu
    linarith only [hp,h,mul_nonneg hn hu]
  have h := lo (1 - F) ⟨hf.2,by simpa using hf.1⟩
  simp only [Matrix.sub_mul, Matrix.one_mul, trace_sub, hx.2, hy, Complex.sub_re,
    Complex.one_re] at h
  exact abs_le.mpr ⟨by simpa only [neg_div] using lo F hf,by linarith only [h]⟩


/-- The projection-commutator bound improves by a factor of two for a
qubit input. One decoder is valid for every available set and score
calibration, any finite output dimension and every finite reference. -/
theorem twice_deficit (K : A → Matrix O (Fin 2) ℂ) (hk : KrausTracePreserving K) :
    ∃ R : A ⊕ O → Matrix (Fin 2) O ℂ, KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Matrix O O ℂ)) (a c s : Bool → ℝ),
        ScoreData K qubitTests available a c s →
          Recovers K R (2 * ∑ j, (1 - s j / |c j|)) := by
  obtain ⟨R,hb,hr,hp⟩ := polar_decoder (pack K)
  have hd := decoder_complete R 0 hp
  refine ⟨decoder R 0,hd,?_⟩
  intro available a c s hdata
  have hm := mass_bound K hk R hb hr hp tests_sharp gap_one hdata
  simp only [deficit, rank_one, one_mul] at hm
  refine ⟨hd,?_⟩
  intro d X hx F hf
  rw [decoder_joint _ _ _ hr]
  have ht := blocks_complete K hk R hr
  have hy := krausReport_trace _ (referenceKraus_complete _ ht d) X
  rw [hx.2] at hy
  have he := reference_variation _ hb.isHermitian ht d X
  apply (scalar_variation _ _ (paired_reference _ hb.isHermitian d) X _ hx hy he F hf).trans
  linarith only [hm]

end
end RecognitionPhysics.Derivation.Quantum.QubitConstant

