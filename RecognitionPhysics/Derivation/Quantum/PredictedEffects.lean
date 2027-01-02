import RecognitionPhysics.Derivation.Quantum.AvailableEffects

namespace RecognitionPhysics.Derivation.Quantum.AvailableEffects

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open Matrix SharpCriterion SharpRate BornBridge UnitaryStep Generator
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {A I J : Type} [Fintype A] [Fintype I]
  [DecidableEq I]
  {K : A → Matrix I I ℂ} {U : Matrix I I ℂ} {S : J → Matrix I I ℂ}

/-- The candidate unitary specifies the only allowed first effect for
each member of a sharp family. -/
def predicted (U : Matrix I I ℂ) (S : J → Matrix I I ℂ) (j : J) : Set (Matrix I I ℂ) :=
  {U * positiveProjection (S j) * Uᴴ}

theorem predicted_effect (hu : Uᴴ * U = 1) (hs : Sharp S) (j : J) :
    IsBinaryEffect (U * positiveProjection (S j) * Uᴴ) := by
  have hp := projection_posSemidef (positiveProjection_hermitian (hs.hermitian j))
    (positiveProjection_idempotent (hs.involution j))
  have hn := projection_posSemidef (negativeProjection_hermitian (hs.hermitian j))
    (negativeProjection_idempotent (hs.involution j))
  have he : U * positiveProjection (S j) * Uᴴ + U * negativeProjection (S j) * Uᴴ = 1 := by
    rw [← Matrix.add_mul,← Matrix.mul_add,projections_add,Matrix.mul_one,Matrix.mul_eq_one_comm.mp hu]
  exact ⟨hp.mul_mul_conjTranspose_same _,(eq_sub_of_add_eq' he).symm ▸ hn.mul_mul_conjTranspose_same U⟩

omit [Fintype A] in
/-- Matching the predicted effect in every test forces each Kraus
operator to be a multiple of the specified unitary. -/
theorem proportional (hu : Uᴴ * U = 1) (hm : ScalarJointCommutant S)
    (h : ∀ j b, U * positiveProjection (S j) * Uᴴ * K b = K b * positiveProjection (S j))
    (b : A) : ∃ z : ℂ, K b = z • U := by
  have hc (j) : Uᴴ * K b * S j = S j * (Uᴴ * K b) := by
    have he := congrArg (Uᴴ * ·) (h j b)
    dsimp only at he
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ (K b)] at he
    have e : S j = (2 : ℂ) • positiveProjection (S j) - 1 := by
      rw [positiveProjection,smul_smul,mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
      abel
    rw [e,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,
      Matrix.smul_mul,he]
  obtain ⟨z,hz⟩ := hm _ hc
  refine ⟨z,?_⟩
  have hg := congrArg (U * ·) hz
  dsimp only at hg
  rwa [← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hu,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one] at hg

theorem implements_of_proportional [DecidableEq A] (hk : KrausTracePreserving K)
    (hu : Uᴴ * U = 1) (h : ∀ b, ∃ z : ℂ, K b = z • U) : Implements K U := by
  apply implements_of_report hu
  intro X
  have he (b : A) :
      K b * X * (K b)ᴴ = U * X * ((K b)ᴴ * K b) * Uᴴ := by
    obtain ⟨z,hz⟩ := h b
    rw [hz,conjTranspose_smul]
    simp only [Matrix.smul_mul,Matrix.mul_smul,hu,Matrix.mul_one]
    rw [smul_comm]
  unfold KrausTracePreserving at hk
  simp only [krausReport,he,← Matrix.sum_mul,← Matrix.mul_sum,hk,Matrix.mul_one]

/-- For a family with scalar joint commutant the fixed predicted tests
certify the *specified* unitary on every input and finite reference.
The tested channel need not be assumed reversible. -/
theorem anchored_iff [DecidableEq A] {read : (A × I × I → ℂ) → ℝ}
    (hr : ReadLaw read) (hk : KrausTracePreserving K) (hu : Uᴴ * U = 1)
    (hs : Sharp S) (hm : ScalarJointCommutant S) (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) :
    BranchData read K S (predicted U S) a c (fun j => |c j|) ↔ Implements K U := by
  constructor
  · intro hd
    have e := (branch_iff hr hk hs _ _ _).mp hd
    apply implements_of_proportional hk hu
    apply proportional hu hm
    intro j b
    obtain ⟨_, F,hf,he⟩ := e j
    have eq : F = _ := (singleton_access (predicted_effect hu hs j)).mp hf
    rw [← eq]
    exact he b
  · intro hv
    rw [unitary_iff hr hk hv hs]
    intro j
    exact ⟨hc j,(singleton_access (predicted_effect hu hs j)).mpr rfl⟩

end
end RecognitionPhysics.Derivation.Quantum.AvailableEffects
