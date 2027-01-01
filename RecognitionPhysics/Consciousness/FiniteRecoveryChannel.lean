import RecognitionPhysics.Consciousness.FiniteDecisionRecovery
import RecognitionPhysics.Consciousness.SpectralKrausNormalization
import RecognitionPhysics.Foundation.NativeCurrentQuantumInstrument
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Basis

namespace RecognitionPhysics.Consciousness.FiniteRecoveryChannel

open Matrix
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.SpectralKrausNormalization
open RecognitionPhysics.Foundation.NativeCurrentQuantumInstrument
open scoped BigOperators ComplexOrder

noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {I O A J : Type*} [Fintype I] [Fintype O] [Fintype A] [Fintype J]
  [DecidableEq I] [DecidableEq O] [DecidableEq A] [DecidableEq J]

def rangeProjection (V : J → Matrix O I ℂ) : Matrix O O ℂ :=
  ∑ a, V a * (V a)ᴴ

theorem rangeProjection_hermitian (V : J → Matrix O I ℂ) :
    (rangeProjection V)ᴴ = rangeProjection V := by
  simp [rangeProjection, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]

theorem rangeProjection_mul (V : J → Matrix O I ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) (b : J) :
    rangeProjection V * V b = V b := by
  have term (a : J) : V a * ((V a)ᴴ * V b) = if a = b then V b else 0 := by
    by_cases h : a = b
    · subst a; simp [hV]
    · simp [hV, h]
  simp only [rangeProjection, Matrix.sum_mul, Matrix.mul_assoc, term]
  simp

theorem rangeProjection_idempotent (V : J → Matrix O I ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) :
    rangeProjection V * rangeProjection V = rangeProjection V := by
  change rangeProjection V * (∑ a, V a * (V a)ᴴ) = rangeProjection V
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, rangeProjection_mul V hV]
  rfl

def unusedProjection (V : J → Matrix O I ℂ) : Matrix O O ℂ :=
  1 - rangeProjection V

theorem unusedProjection_hermitian (V : J → Matrix O I ℂ) :
    (unusedProjection V)ᴴ = unusedProjection V := by
  simp [unusedProjection, rangeProjection_hermitian]

theorem unusedProjection_idempotent (V : J → Matrix O I ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) :
    unusedProjection V * unusedProjection V = unusedProjection V := by
  simp only [unusedProjection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, rangeProjection_idempotent V hV]
  abel

theorem unusedProjection_mul (V : J → Matrix O I ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) (a : J) :
    unusedProjection V * V a = 0 := by
  simp [unusedProjection, Matrix.sub_mul, rangeProjection_mul V hV]

def recoveryKraus (V : J → Matrix O I ℂ) (base : I) :
    J ⊕ O → Matrix I O ℂ
  | .inl a => (V a)ᴴ
  | .inr o => Matrix.single base o (1 : ℂ) * unusedProjection V

theorem sum_single_diagonal :
    (∑ o : O, Matrix.single o o (1 : ℂ)) = (1 : Matrix O O ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single, Matrix.one_apply, Matrix.of_apply, ite_and]

theorem recoveryKraus_complete (V : J → Matrix O I ℂ) (base : I)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) :
    KrausTracePreserving (recoveryKraus V base) := by
  have hc : (∑ o : O, (Matrix.single base o (1 : ℂ) * unusedProjection V)ᴴ *
      (Matrix.single base o (1 : ℂ) * unusedProjection V)) = unusedProjection V := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
      unusedProjection_hermitian]
    simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single _ _ _),
      Matrix.single_mul_single_same, one_mul]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, sum_single_diagonal,
      Matrix.one_mul, unusedProjection_idempotent V hV]
  unfold KrausTracePreserving
  rw [Fintype.sum_sum_type]
  simp only [recoveryKraus, Matrix.conjTranspose_conjTranspose]
  rw [hc]
  change rangeProjection V + (1 - rangeProjection V) = 1
  abel

theorem recoveryKraus_branch (V : J → Matrix O I ℂ) (base : I)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0)
    (a : J) (X : Matrix I I ℂ) :
    krausReport (recoveryKraus V base) (V a * X * (V a)ᴴ) = X := by
  unfold krausReport
  rw [Fintype.sum_sum_type]
  have hl : (∑ b : J, recoveryKraus V base (.inl b) *
      (V a * X * (V a)ᴴ) * (recoveryKraus V base (.inl b))ᴴ) = X := by
    simp only [recoveryKraus, Matrix.conjTranspose_conjTranspose]
    have term (b : J) : (V b)ᴴ * (V a * X * (V a)ᴴ) * V b =
        if b = a then X else 0 := by
      calc
        _ = ((V b)ᴴ * V a) * X * ((V a)ᴴ * V b) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          by_cases h : b = a
          · subst b; simp [hV]
          · simp [hV, h, Ne.symm h]
    simp_rw [term]
    simp
  have hr : (∑ o : O, recoveryKraus V base (.inr o) *
      (V a * X * (V a)ᴴ) * (recoveryKraus V base (.inr o))ᴴ) = 0 := by
    apply Finset.sum_eq_zero
    intro o _
    simp only [recoveryKraus]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc
      (Matrix.single base o (1 : ℂ)), unusedProjection_mul V hV, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hl, hr, add_zero]

theorem krausReport_sum {T : Type*} [Fintype T]
    (K : A → Matrix O I ℂ) (X : T → Matrix I I ℂ) :
    krausReport K (∑ t, X t) = ∑ t, krausReport K (X t) := by
  simp only [krausReport, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem krausReport_smul (K : A → Matrix O I ℂ) (c : ℂ) (X : Matrix I I ℂ) :
    krausReport K (c • X) = c • krausReport K X := by
  simp [krausReport, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem recoveryKraus_weighted (V : J → Matrix O I ℂ) (base : I)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0)
    (p : J → ℂ) (hp : ∑ a, p a = 1) (X : Matrix I I ℂ) :
    krausReport (recoveryKraus V base) (∑ a, p a • (V a * X * (V a)ᴴ)) = X := by
  rw [krausReport_sum]
  simp_rw [krausReport_smul, recoveryKraus_branch V base hV]
  rw [← Finset.sum_smul, hp, one_smul]

theorem reference_slice (K : A → Matrix O I ℂ) (d : ℕ)
    (X : Matrix (I × Fin d) (I × Fin d) ℂ) (r s : Fin d) :
    (fun i j => krausReport (referenceKraus K d) X (i,r) (j,s)) =
      krausReport K (fun i j => X (i,r) (j,s)) := by
  ext i j
  simp only [krausReport, referenceKraus, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  simp only [Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    apply_ite (star : ℂ → ℂ), star_zero, Fintype.sum_ite_eq]

theorem reference_leftInverse {B : Type*} [Fintype B] [DecidableEq B]
    (K : A → Matrix O I ℂ) (R : B → Matrix I O ℂ)
    (h : ∀ X, krausReport R (krausReport K X) = X)
    (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) = X := by
  ext ⟨i,r⟩ ⟨j,s⟩
  have hs := reference_slice R d (krausReport (referenceKraus K d) X) r s
  rw [reference_slice K d X r s, h] at hs
  exact congrFun (congrFun hs i) j

theorem krausReport_trace (K : A → Matrix O I ℂ)
    (hK : KrausTracePreserving K) (X : Matrix I I ℂ) :
    Matrix.trace (krausReport K X) = Matrix.trace X := by
  exact instrumentEvent_trace_total K hK X

theorem krausReport_completely_positive (K : A → Matrix O I ℂ) (d : ℕ)
    {X : Matrix (I × Fin d) (I × Fin d) ℂ} (hX : X.PosSemidef) :
    (krausReport (referenceKraus K d) X).PosSemidef := by
  exact instrumentEvent_completely_positive K Finset.univ (Fin d) hX

def mixKraus (K : A → Matrix O I ℂ) (U : Matrix A A ℂ) (b : A) : Matrix O I ℂ :=
  ∑ a, U a b • K a

theorem mixKraus_gram (K : A → Matrix O I ℂ) (α U : Matrix A A ℂ)
    (hgram : ∀ a b, (K a)ᴴ * K b = α a b • (1 : Matrix I I ℂ)) (r s : A) :
    (mixKraus K U r)ᴴ * mixKraus K U s =
      (Uᴴ * α * U) r s • (1 : Matrix I I ℂ) := by
  simp only [mixKraus, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    hgram, Finset.smul_sum, smul_smul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

theorem mixKraus_report (K : A → Matrix O I ℂ) (U : Matrix A A ℂ)
    (hU : U * Uᴴ = 1) (X : Matrix I I ℂ) :
    krausReport (mixKraus K U) X = krausReport K X := by
  have hu (a b : A) : (∑ r, U a r * star (U b r)) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix A A ℂ => M a b) hU
  simp only [krausReport, mixKraus, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  calc
    (∑ r, ∑ b, ∑ a, (star (U b r) * U a r) •
        (K a * X * (K b)ᴴ)) =
        ∑ b, ∑ a, (∑ r, U a r * star (U b r)) • (K a * X * (K b)ᴴ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul, mul_comm]
    _ = ∑ a, K a * X * (K a)ᴴ := by
      simp_rw [hu]
      simp

theorem spectral_kraus (K : A → Matrix O I ℂ) (α : Matrix A A ℂ)
    (hα : α.PosSemidef)
    (hgram : ∀ a b, (K a)ᴴ * K b = α a b • (1 : Matrix I I ℂ)) :
    ∃ (L : A → Matrix O I ℂ) (p : A → ℝ),
      (∀ a, 0 ≤ p a) ∧
      (∀ a b, (L a)ᴴ * L b =
        (if a = b then (p a : ℂ) else 0) • (1 : Matrix I I ℂ)) ∧
      (∀ X, krausReport L X = krausReport K X) ∧
      (∑ a, (p a : ℂ)) = α.trace := by
  let U : Matrix A A ℂ := hα.isHermitian.eigenvectorUnitary
  refine ⟨mixKraus K U, hα.isHermitian.eigenvalues, hα.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · intro a b
    rw [mixKraus_gram K α U hgram]
    have hd : Uᴴ * α * U = Matrix.diagonal (fun a =>
        (hα.isHermitian.eigenvalues a : ℂ)) := by
      simpa only [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] using
        hα.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [hd]
    simp [Matrix.diagonal_apply]
  · intro X
    exact mixKraus_report K U (Unitary.coe_mul_star_self _) X
  · exact hα.isHermitian.trace_eq_sum_eigenvalues.symm

theorem fullRecoveryTarget_of_weighted (K : A → Matrix O I ℂ)
    (V : J → Matrix O I ℂ) (base : I)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0)
    (p : J → ℂ) (hp : ∑ a, p a = 1)
    (hreport : ∀ X, krausReport K X = ∑ a, p a • (V a * X * (V a)ᴴ)) :
    FullRecoveryTarget K := by
  let e := (Fintype.equivFin (J ⊕ O)).symm
  let R : Fin (Fintype.card (J ⊕ O)) → Matrix I O ℂ := fun a => recoveryKraus V base (e a)
  have htp : KrausTracePreserving R := by
    change (∑ a, (recoveryKraus V base (e a))ᴴ * recoveryKraus V base (e a)) = 1
    exact (e.sum_comp (fun a => (recoveryKraus V base a)ᴴ * recoveryKraus V base a)).trans
      (recoveryKraus_complete V base hV)
  have he (Y : Matrix O O ℂ) : krausReport R Y = krausReport (recoveryKraus V base) Y := by
    exact e.sum_comp (fun a => recoveryKraus V base a * Y * (recoveryKraus V base a)ᴴ)
  have hleft (X : Matrix I I ℂ) : krausReport R (krausReport K X) = X := by
    rw [he, hreport]
    exact recoveryKraus_weighted V base hV p hp X
  exact ⟨Fintype.card (J ⊕ O), R, htp, hleft, reference_leftInverse K R hleft⟩

theorem fullRecoveryTarget_of_scalarGram (K : A → Matrix O I ℂ)
    (α : Matrix A A ℂ) (base : I) (hα : α.PosSemidef) (htrace : α.trace = 1)
    (hgram : ∀ a b, (K a)ᴴ * K b = α a b • (1 : Matrix I I ℂ)) :
    FullRecoveryTarget K := by
  classical
  obtain ⟨L, p, hp, hL, hreport, hsum⟩ := spectral_kraus K α hα hgram
  apply fullRecoveryTarget_of_weighted K (normalizedKraus L p) base
    (normalizedKraus_gram L p hp hL) (normalizedWeight p)
    (normalizedWeight_sum p (hsum.trans htrace))
  intro X
  rw [← hreport X]
  exact normalizedKraus_report L p hp hL X

theorem trace_preserving_scalarGram_fullRecovery (K : A → Matrix O I ℂ)
    (base : I) (htp : KrausTracePreserving K)
    (hgram : ∀ a b, (K a)ᴴ * K b = scalarGram K base a b • (1 : Matrix I I ℂ)) :
    FullRecoveryTarget K :=
  fullRecoveryTarget_of_scalarGram K (scalarGram K base) base
    (scalarGram_posSemidef K base) (scalarGram_trace_one K base htp) hgram

theorem referenceKraus_complete (K : A → Matrix O I ℂ)
    (hK : KrausTracePreserving K) (d : ℕ) :
    KrausTracePreserving (referenceKraus K d) :=
  withReference_complete K hK (Fin d)

theorem fullRecoveryTarget_CPTP (K : A → Matrix O I ℂ) (h : FullRecoveryTarget K) :
    ∃ (n : ℕ) (R : Fin n → Matrix I O ℂ),
      KrausTracePreserving R ∧
      (∀ X, krausReport R (krausReport K X) = X) ∧
      (∀ d (X : Matrix (I × Fin d) (I × Fin d) ℂ),
        krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) = X) ∧
      (∀ d (Y : Matrix (O × Fin d) (O × Fin d) ℂ),
        Matrix.trace (krausReport (referenceKraus R d) Y) = Matrix.trace Y) ∧
      (∀ d (Y : Matrix (O × Fin d) (O × Fin d) ℂ), Y.PosSemidef →
        (krausReport (referenceKraus R d) Y).PosSemidef) := by
  obtain ⟨n, R, hR, hleft, href⟩ := h
  exact ⟨n, R, hR, hleft, href,
    fun d Y => krausReport_trace _ (referenceKraus_complete R hR d) Y,
    fun d _ hY => krausReport_completely_positive R d hY⟩

def orthogonalDilation (V : J → Matrix O I ℂ) : Matrix O (I × J) ℂ :=
  fun o ia => V ia.2 o ia.1

theorem orthogonalDilation_isometry (V : J → Matrix O I ℂ)
    (hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0) :
    (orthogonalDilation V)ᴴ * orthogonalDilation V = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change ((V a)ᴴ * V b) i j = (1 : Matrix (I × J) (I × J) ℂ) (i,a) (j,b)
  rw [hV]
  by_cases h : a = b
  · subst b; simp [Matrix.one_apply]
  · simp [h]

theorem orthogonalDilation_report (V : J → Matrix O I ℂ) (p : J → ℂ)
    (X : Matrix I I ℂ) :
    orthogonalDilation V * (Matrix.kronecker X (Matrix.diagonal p)) *
      (orthogonalDilation V)ᴴ = ∑ a, p a • (V a * X * (V a)ᴴ) := by
  ext i j
  simp only [orthogonalDilation, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero,
    Fintype.sum_ite_eq']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

def ReversibleFormTarget (K : A → Matrix O I ℂ) : Prop :=
  ∃ (n : ℕ) (W : Matrix O (I × Fin n) ℂ) (τ : Matrix (Fin n) (Fin n) ℂ),
    Wᴴ * W = 1 ∧ τ.PosSemidef ∧ τ.trace = 1 ∧
      ∀ X, krausReport K X = W * Matrix.kronecker X τ * Wᴴ

theorem reversibleForm_of_scalarGram (K : A → Matrix O I ℂ)
    (α : Matrix A A ℂ) (hα : α.PosSemidef) (htrace : α.trace = 1)
    (hgram : ∀ a b, (K a)ᴴ * K b = α a b • (1 : Matrix I I ℂ)) :
    ReversibleFormTarget K := by
  classical
  obtain ⟨L, p, hp, hL, hreport, hsum⟩ := spectral_kraus K α hα hgram
  let e := (Fintype.equivFin {a // p a ≠ 0}).symm
  let V := fun a => normalizedKraus L p (e a)
  let q := fun a => normalizedWeight p (e a)
  have hV : ∀ a b, (V a)ᴴ * V b = if a = b then 1 else 0 := by
    intro a b
    simpa only [V, e.injective.eq_iff] using normalizedKraus_gram L p hp hL (e a) (e b)
  refine ⟨_, orthogonalDilation V, Matrix.diagonal q,
    orthogonalDilation_isometry V hV, ?_, ?_, ?_⟩
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro a
    change (0 : ℂ) ≤ (p (e a) : ℂ)
    exact_mod_cast hp (e a)
  · rw [Matrix.trace_diagonal]
    exact (e.sum_comp (normalizedWeight p)).trans (normalizedWeight_sum p (hsum.trans htrace))
  · intro X
    rw [orthogonalDilation_report, ← hreport X, normalizedKraus_report L p hp hL]
    exact (e.sum_comp (fun a => normalizedWeight p a •
      (normalizedKraus L p a * X * (normalizedKraus L p a)ᴴ))).symm

theorem trace_preserving_scalarGram_reversibleForm (K : A → Matrix O I ℂ)
    (base : I) (htp : KrausTracePreserving K)
    (hgram : ∀ a b, (K a)ᴴ * K b = scalarGram K base a b • (1 : Matrix I I ℂ)) :
    ReversibleFormTarget K :=
  reversibleForm_of_scalarGram K (scalarGram K base)
    (scalarGram_posSemidef K base) (scalarGram_trace_one K base htp) hgram

end
end RecognitionPhysics.Consciousness.FiniteRecoveryChannel
