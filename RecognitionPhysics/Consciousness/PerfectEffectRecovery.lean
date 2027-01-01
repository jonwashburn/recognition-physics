import RecognitionPhysics.Consciousness.FiniteDecisionRecovery

namespace RecognitionPhysics.Consciousness.PerfectEffectRecovery

open Matrix
open RecognitionPhysics.Ethics.DecisionRecoveryAlgebra
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A P Q : Type*}
  [Fintype I] [Fintype O] [Fintype A] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq O]

lemma krausReport_smul (K : A → Matrix O I ℂ) (c : ℂ) (ρ : Matrix I I ℂ) :
    krausReport K (c • ρ) = c • krausReport K ρ := by
  simp only [krausReport, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma krausReport_trace (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) (ρ : Matrix I I ℂ) :
    (krausReport K ρ).trace = ρ.trace := by
  unfold krausReport
  rw [Matrix.trace_sum]
  rw [Finset.sum_congr rfl (fun a _ => Matrix.trace_mul_cycle (K a) ρ
    (K a).conjTranspose)]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hTP, Matrix.one_mul]

lemma perfect_probability_complement_zero (K : A → Matrix O I ℂ)
    (hTP : KrausTracePreserving K) (F : Matrix O O ℂ) (ρ : Matrix I I ℂ)
    (hρ : ρ.trace = 1) (hp : (F * krausReport K ρ).trace = 1) :
    ((1 - F) * krausReport K ρ).trace = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    krausReport_trace K hTP, hρ, hp, sub_self]

def PerfectlyDistinguished (K : A → Matrix O I ℂ)
    (ρ σ : Matrix I I ℂ) : Prop :=
  ∃ F : Matrix O O ℂ, F.PosSemidef ∧ (1 - F).PosSemidef ∧
    (F * krausReport K ρ).trace = 1 ∧ (F * krausReport K σ).trace = 0

lemma zero_error_unscale (K : A → Matrix O I ℂ) (F : Matrix O O ℂ)
    (c : ℂ) (hc : c ≠ 0) (ρ : Matrix I I ℂ)
    (hz : (F * krausReport K (c • ρ)).trace = 0) :
    (F * krausReport K ρ).trace = 0 := by
  rw [krausReport_smul, Matrix.mul_smul, Matrix.trace_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hc

lemma compression_diag
    (F : Matrix O O ℂ) (B : Matrix O P ℂ) (j : P) :
    (B.conjTranspose * F * B) j j =
      star (fun r => B r j) ⬝ᵥ (F *ᵥ (fun r => B r j)) := by
  change
    (∑ k, (∑ r, star (B r j) * F r k) * B k j) =
      ∑ r, star (B r j) * ∑ k, F r k * B k j
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma effect_mul_eq_zero_of_trace_compression
    {F : Matrix O O ℂ} (hF : F.PosSemidef)
    (B : Matrix O P ℂ)
    (ht : (B.conjTranspose * F * B).trace = 0) : F * B = 0 := by
  classical
  have hm : B.conjTranspose * F * B = 0 :=
    (hF.conjTranspose_mul_mul_same B).trace_eq_zero_iff.mp ht
  ext r j
  change (F *ᵥ (fun s => B s j)) r = 0
  have hq : star (fun s => B s j) ⬝ᵥ (F *ᵥ (fun s => B s j)) = 0 := by
    rw [← compression_diag F B j]
    exact congrArg (fun M : Matrix P P ℂ => M j j) hm
  exact congrFun ((hF.dotProduct_mulVec_zero_iff _).mp hq) r

lemma trace_effect_report_factor
    (K : A → Matrix O I ℂ) (F : Matrix O O ℂ) (X : Matrix I P ℂ) :
    (F * krausReport K (X * X.conjTranspose)).trace =
      ∑ a, ((K a * X).conjTranspose * F * (K a * X)).trace := by
  simp only [krausReport, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    (Matrix.trace_mul_cycle F (K a * X) (K a * X).conjTranspose)

lemma effect_annihilates_each_kraus_factor
    (K : A → Matrix O I ℂ) {F : Matrix O O ℂ} (hF : F.PosSemidef)
    (X : Matrix I P ℂ)
    (hz : (F * krausReport K (X * X.conjTranspose)).trace = 0) (a : A) :
    F * (K a * X) = 0 := by
  have hs :
      (∑ b, ((K b * X).conjTranspose * F * (K b * X)).trace) = 0 :=
    (trace_effect_report_factor K F X).symm.trans hz
  have hn : ∀ b ∈ (Finset.univ : Finset A),
      0 ≤ ((K b * X).conjTranspose * F * (K b * X)).trace :=
    fun b _ => (hF.conjTranspose_mul_mul_same (K b * X)).trace_nonneg
  apply effect_mul_eq_zero_of_trace_compression hF (K a * X)
  exact (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs a (Finset.mem_univ a)

lemma perfect_effect_kraus_factor_orthogonal
    (K : A → Matrix O I ℂ) {F : Matrix O O ℂ}
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (X : Matrix I P ℂ) (Y : Matrix I Q ℂ)
    (hplus : ((1 - F) * krausReport K (X * X.conjTranspose)).trace = 0)
    (hminus : (F * krausReport K (Y * Y.conjTranspose)).trace = 0)
    (a b : A) : (K a * X).conjTranspose * (K b * Y) = 0 := by
  have hx := effect_annihilates_each_kraus_factor K hFc X hplus a
  have hy := effect_annihilates_each_kraus_factor K hF Y hminus b
  have hfix : F * (K a * X) = K a * X := by
    have hh : K a * X - F * (K a * X) = 0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using hx
    exact (sub_eq_zero.mp hh).symm
  calc
    (K a * X).conjTranspose * (K b * Y) =
        (F * (K a * X)).conjTranspose * (K b * Y) := by rw [hfix]
    _ = (K a * X).conjTranspose * (F * (K b * Y)) := by
      rw [Matrix.conjTranspose_mul, hF.isHermitian.eq]
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hy, Matrix.mul_zero]

lemma perfect_effect_cross_compression_zero
    (K : A → Matrix O I ℂ) {F : Matrix O O ℂ}
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (X : Matrix I P ℂ) (Y : Matrix I Q ℂ)
    (hplus : ((1 - F) * krausReport K (X * X.conjTranspose)).trace = 0)
    (hminus : (F * krausReport K (Y * Y.conjTranspose)).trace = 0)
    (a b : A) :
    X.conjTranspose * ((K a).conjTranspose * K b) * Y = 0 := by
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    perfect_effect_kraus_factor_orthogonal K hF hFc X Y hplus hminus a b

lemma perfect_probability_factors_orthogonal
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    (X : Matrix I P ℂ) (Y : Matrix I Q ℂ)
    (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (htrace : (c • (X * X.conjTranspose)).trace = 1)
    (hg : PerfectlyDistinguished K (c • (X * X.conjTranspose))
      (d • (Y * Y.conjTranspose))) (a b : A) :
    (K a * X).conjTranspose * (K b * Y) = 0 := by
  obtain ⟨F, hF, hFc, hp, hm⟩ := hg
  have hz := perfect_probability_complement_zero K hTP F _ htrace hp
  exact perfect_effect_kraus_factor_orthogonal K hF hFc X Y
    (zero_error_unscale K (1 - F) c hc _ hz)
    (zero_error_unscale K F d hd _ hm) a b

def pureFactor (v : I → ℂ) : Matrix I Unit ℂ := fun i _ => v i

def pureMatrix (v : I → ℂ) : Matrix I I ℂ := Matrix.vecMulVec v (star v)

lemma pureFactor_mul_conjTranspose (v : I → ℂ) :
    pureFactor v * (pureFactor v).conjTranspose = pureMatrix v := by
  ext i j
  simp [pureFactor, pureMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec]

lemma pureMatrix_posSemidef (v : I → ℂ) : (pureMatrix v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma pureMatrix_smul (c : ℂ) (v : I → ℂ) :
    pureMatrix (c • v) = (c * star c) • pureMatrix v := by
  simp only [pureMatrix, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, mul_comm c (star c)]

lemma inv_sqrt_two_weight :
    (Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv, hs]

lemma mul_pureFactor (K : Matrix O I ℂ) (v : I → ℂ) :
    K * pureFactor v = pureFactor (K *ᵥ v) := rfl

lemma perfect_probability_vectors_orthogonal
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    (v w : I → ℂ) (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (htrace : (c • pureMatrix v).trace = 1)
    (hg : PerfectlyDistinguished K (c • pureMatrix v) (d • pureMatrix w))
    (a b : A) : star (K a *ᵥ v) ⬝ᵥ (K b *ᵥ w) = 0 := by
  have hh := perfect_probability_factors_orthogonal K hTP
    (pureFactor v) (pureFactor w) c d hc hd
    (by simpa only [pureFactor_mul_conjTranspose] using htrace)
    (by simpa only [pureFactor_mul_conjTranspose] using hg) a b
  rw [mul_pureFactor, mul_pureFactor] at hh
  exact congrArg (fun M : Matrix Unit Unit ℂ => M () ()) hh

def basisVector (j : I) : I → ℂ := Pi.single j 1

def basisState (j : I) : Matrix I I ℂ := pureMatrix (basisVector j)

def plusState (j k : I) : Matrix I I ℂ :=
  (2 : ℂ)⁻¹ • pureMatrix (basisVector j + basisVector k)

def minusState (j k : I) : Matrix I I ℂ :=
  (2 : ℂ)⁻¹ • pureMatrix (basisVector j - basisVector k)

lemma plusState_eq_normalized_vector (j k : I) :
    plusState j k =
      pureMatrix ((Real.sqrt 2 : ℂ)⁻¹ • (basisVector j + basisVector k)) := by
  rw [pureMatrix_smul, inv_sqrt_two_weight]
  rfl

lemma minusState_eq_normalized_vector (j k : I) :
    minusState j k =
      pureMatrix ((Real.sqrt 2 : ℂ)⁻¹ • (basisVector j - basisVector k)) := by
  rw [pureMatrix_smul, inv_sqrt_two_weight]
  rfl

lemma basisState_posSemidef (j : I) : (basisState j).PosSemidef :=
  pureMatrix_posSemidef _

lemma basisState_trace (j : I) : (basisState j).trace = 1 := by
  simp [basisState, pureMatrix, basisVector, Matrix.trace_vecMulVec,
    Pi.star_single]

lemma plusState_posSemidef (j k : I) : (plusState j k).PosSemidef := by
  exact (pureMatrix_posSemidef _).smul (by
    norm_num [Complex.le_def] : (0 : ℂ) ≤ (2 : ℂ)⁻¹)

lemma minusState_posSemidef (j k : I) : (minusState j k).PosSemidef := by
  exact (pureMatrix_posSemidef _).smul (by
    norm_num [Complex.le_def] : (0 : ℂ) ≤ (2 : ℂ)⁻¹)

lemma plusState_trace (j k : I) (hjk : j ≠ k) : (plusState j k).trace = 1 := by
  norm_num [plusState, pureMatrix, basisVector, Matrix.trace_smul,
    Matrix.trace_vecMulVec, star_add, Pi.star_single, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, hjk, Ne.symm hjk]

lemma minusState_trace (j k : I) (hjk : j ≠ k) : (minusState j k).trace = 1 := by
  norm_num [minusState, pureMatrix, basisVector, Matrix.trace_smul,
    Matrix.trace_vecMulVec, star_sub, Pi.star_single, sub_dotProduct,
    dotProduct_sub, single_dotProduct, Pi.single_apply, hjk, Ne.symm hjk]

lemma basis_perfect_guess_columnInner_zero
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    (j k : I) (hg : PerfectlyDistinguished K (basisState j) (basisState k))
    (a b : A) : columnInner (K a) (K b) j k = 0 := by
  have hh := perfect_probability_vectors_orthogonal K hTP
    (basisVector j) (basisVector k) 1 1 one_ne_zero one_ne_zero
    (by simpa [basisState] using basisState_trace j)
    (by simpa [basisState] using hg) a b
  simpa only [basisVector, Matrix.mulVec_single_one, columnInner, dotProduct,
    Pi.star_apply] using hh

lemma superposition_perfect_guess_sumDifferenceInner_zero
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K)
    (j k : I) (hjk : j ≠ k)
    (hg : PerfectlyDistinguished K (plusState j k) (minusState j k))
    (a b : A) : sumDifferenceInner (K a) (K b) j k = 0 := by
  have hh := perfect_probability_vectors_orthogonal K hTP
    (basisVector j + basisVector k) (basisVector j - basisVector k)
    (2 : ℂ)⁻¹ (2 : ℂ)⁻¹ (by norm_num) (by norm_num)
    (plusState_trace j k hjk) hg a b
  simpa only [basisVector, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_single_one, sumDifferenceInner, dotProduct, Pi.star_apply,
    Pi.add_apply, Pi.sub_apply] using hh

def FiniteBinaryGuesses (K : A → Matrix O I ℂ) : Prop :=
  (∀ j k : I, j ≠ k → PerfectlyDistinguished K (basisState j) (basisState k)) ∧
  (∀ j k : I, j ≠ k → PerfectlyDistinguished K (plusState j k) (minusState j k))

theorem finite_binary_guesses_force_scalar_gram
    (K : A → Matrix O I ℂ) (hTP : KrausTracePreserving K) (base : I)
    (hg : FiniteBinaryGuesses K) (a b : A) :
    (K a).conjTranspose * K b = scalarGram K base a b • (1 : Matrix I I ℂ) := by
  apply kraus_gram_scalar_of_binary_decisions K base
  · intro a b j k hjk
    exact basis_perfect_guess_columnInner_zero K hTP j k (hg.1 j k hjk) a b
  · intro a b j k hjk
    exact superposition_perfect_guess_sumDifferenceInner_zero K hTP j k hjk
      (hg.2 j k hjk) a b

end
end RecognitionPhysics.Consciousness.PerfectEffectRecovery
