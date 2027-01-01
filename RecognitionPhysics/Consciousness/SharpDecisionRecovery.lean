import RecognitionPhysics.Consciousness.PerfectEffectRecovery

namespace RecognitionPhysics.Consciousness.SharpDecisionRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.PerfectEffectRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A J : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

def positiveProjection (S : Matrix I I ℂ) : Matrix I I ℂ := (2 : ℂ)⁻¹ • (1 + S)
def negativeProjection (S : Matrix I I ℂ) : Matrix I I ℂ := (2 : ℂ)⁻¹ • (1 - S)

theorem projections_add (S : Matrix I I ℂ) :
    positiveProjection S + negativeProjection S = 1 := by
  unfold positiveProjection negativeProjection
  module

theorem projections_sub (S : Matrix I I ℂ) :
    positiveProjection S - negativeProjection S = S := by
  unfold positiveProjection negativeProjection
  module

theorem positiveProjection_hermitian {S : Matrix I I ℂ} (hS : S.IsHermitian) :
    (positiveProjection S).IsHermitian := by
  unfold positiveProjection Matrix.IsHermitian
  simp [Matrix.conjTranspose_smul, hS.eq]

theorem negativeProjection_hermitian {S : Matrix I I ℂ} (hS : S.IsHermitian) :
    (negativeProjection S).IsHermitian := by
  unfold negativeProjection Matrix.IsHermitian
  simp [Matrix.conjTranspose_smul, hS.eq]

theorem positiveProjection_idempotent {S : Matrix I I ℂ} (hS : S * S = 1) :
    positiveProjection S * positiveProjection S = positiveProjection S := by
  unfold positiveProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hS]
  module

theorem negativeProjection_idempotent {S : Matrix I I ℂ} (hS : S * S = 1) :
    negativeProjection S * negativeProjection S = negativeProjection S := by
  unfold negativeProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS]
  module

theorem projection_posSemidef {P : Matrix I I ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  simpa only [hP.eq, hp] using h

theorem projection_trace_ne_zero {P : Matrix I I ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) (hne : P ≠ 0) : P.trace ≠ 0 := by
  exact mt (projection_posSemidef hP hp).trace_eq_zero_iff.mp hne

def projectorState (P : Matrix I I ℂ) : Matrix I I ℂ := P.trace⁻¹ • P

theorem projectorState_trace {P : Matrix I I ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) (hne : P ≠ 0) :
    (projectorState P).trace = 1 := by
  simp only [projectorState, Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (projection_trace_ne_zero hP hp hne)

theorem projectorState_posSemidef {P : Matrix I I ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) : (projectorState P).PosSemidef := by
  exact (projection_posSemidef hP hp).smul
    (inv_nonneg.mpr (projection_posSemidef hP hp).trace_nonneg)

theorem commute_of_cross_blocks {P Q G : Matrix I I ℂ}
    (hsum : P + Q = 1) (hpq : P * G * Q = 0) (hqp : Q * G * P = 0) :
    G * (P - Q) = (P - Q) * G := by
  have hGP : G * P = P * G * P := by
    calc
      G * P = (P + Q) * G * P := by rw [hsum, Matrix.one_mul]
      _ = P * G * P := by rw [Matrix.add_mul, Matrix.add_mul, hqp, add_zero]
  have hPG : P * G = P * G * P := by
    calc
      P * G = P * G * (P + Q) := by rw [hsum, Matrix.mul_one]
      _ = P * G * P := by rw [Matrix.mul_add, hpq, add_zero]
  have hGQ : G * Q = Q * G * Q := by
    calc
      G * Q = (P + Q) * G * Q := by rw [hsum, Matrix.one_mul]
      _ = Q * G * Q := by rw [Matrix.add_mul, Matrix.add_mul, hpq, zero_add]
  have hQG : Q * G = Q * G * Q := by
    calc
      Q * G = Q * G * (P + Q) := by rw [hsum, Matrix.mul_one]
      _ = Q * G * Q := by rw [Matrix.mul_add, hqp, zero_add]
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact congrArg₂ (· - ·) (hGP.trans hPG.symm) (hGQ.trans hQG.symm)

def ScalarJointCommutant (S : J → Matrix I I ℂ) : Prop :=
  ∀ G : Matrix I I ℂ, (∀ j, G * S j = S j * G) → ∃ c : ℂ, G = c • 1

theorem scalar_gram_of_sharp_cross_blocks
    (S : J → Matrix I I ℂ) (hcomm : ScalarJointCommutant S)
    (K : A → Matrix O I ℂ)
    (cross : ∀ j a b,
      positiveProjection (S j) * ((K a).conjTranspose * K b) *
        negativeProjection (S j) = 0)
    (hS : ∀ j, (S j).IsHermitian) :
    ∀ a b, ∃ c : ℂ, (K a).conjTranspose * K b = c • 1 := by
  intro a b
  apply hcomm
  intro j
  have reverse : negativeProjection (S j) * ((K a).conjTranspose * K b) *
      positiveProjection (S j) = 0 := by
    have h := congrArg Matrix.conjTranspose (cross j b a)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (positiveProjection_hermitian (hS j)).eq,
      (negativeProjection_hermitian (hS j)).eq, Matrix.conjTranspose_zero,
      Matrix.mul_assoc] using h
  have h := commute_of_cross_blocks (projections_add (S j)) (cross j a b) reverse
  rwa [projections_sub] at h

theorem zero_error_remove_projector_normalization
    (K : A → Matrix O I ℂ) (F : Matrix O O ℂ) {P : Matrix I I ℂ}
    (ht : P.trace ≠ 0)
    (hz : (F * krausReport K (projectorState P)).trace = 0) :
    (F * krausReport K P).trace = 0 := by
  have h : P.trace⁻¹ * (F * krausReport K P).trace = 0 := by
    simpa only [projectorState, krausReport_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul] using hz
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ht)

theorem perfect_projector_decision_cross
    (K : A → Matrix O I ℂ) (htp : KrausTracePreserving K)
    {P Q : Matrix I I ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hpp : P * P = P) (hqq : Q * Q = Q) (hp : P ≠ 0) (hq : Q ≠ 0)
    {F : Matrix O O ℂ} (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hplus : (F * krausReport K (projectorState P)).trace = 1)
    (hminus : (F * krausReport K (projectorState Q)).trace = 0)
    (a b : A) : P * ((K a).conjTranspose * K b) * Q = 0 := by
  have ep := perfect_probability_complement_zero K htp F (projectorState P)
    (projectorState_trace hP hpp hp) hplus
  have up := zero_error_remove_projector_normalization K (1 - F)
    (projection_trace_ne_zero hP hpp hp) ep
  have um := zero_error_remove_projector_normalization K F
    (projection_trace_ne_zero hQ hqq hq) hminus
  have result := perfect_effect_cross_compression_zero K hF hFc P Q
    (by simpa only [hP.eq, hpp] using up)
    (by simpa only [hQ.eq, hqq] using um) a b
  simpa only [hP.eq] using result

def PerfectSharpDecisions (K : A → Matrix O I ℂ) (S : J → Matrix I I ℂ) : Prop :=
  ∀ j, ∃ F : Matrix O O ℂ, F.PosSemidef ∧ (1 - F).PosSemidef ∧
    (F * krausReport K (projectorState (positiveProjection (S j)))).trace = 1 ∧
    (F * krausReport K (projectorState (negativeProjection (S j)))).trace = 0

theorem scalar_gram_of_perfect_sharp_decisions
    (K : A → Matrix O I ℂ) (base : I) (htp : KrausTracePreserving K)
    (S : J → Matrix I I ℂ) (hS : ∀ j, (S j).IsHermitian)
    (hSS : ∀ j, S j * S j = 1)
    (hplus : ∀ j, positiveProjection (S j) ≠ 0)
    (hminus : ∀ j, negativeProjection (S j) ≠ 0)
    (hcomm : ScalarJointCommutant S) (hperfect : PerfectSharpDecisions K S) :
    ∀ a b, (K a).conjTranspose * K b = scalarGram K base a b • 1 := by
  have cross : ∀ j a b,
      positiveProjection (S j) * ((K a).conjTranspose * K b) *
        negativeProjection (S j) = 0 := by
    intro j a b
    obtain ⟨F, hF, hFc, hp, hm⟩ := hperfect j
    exact perfect_projector_decision_cross K htp
      (positiveProjection_hermitian (hS j)) (negativeProjection_hermitian (hS j))
      (positiveProjection_idempotent (hSS j)) (negativeProjection_idempotent (hSS j))
      (hplus j) (hminus j) hF hFc hp hm a b
  intro a b
  obtain ⟨c, hc⟩ := scalar_gram_of_sharp_cross_blocks S hcomm K cross hS a b
  have he : scalarGram K base a b = c := by
    change ((K a).conjTranspose * K b) base base = c
    rw [hc]
    simp
  simpa only [he] using hc

end
end RecognitionPhysics.Consciousness.SharpDecisionRecovery
