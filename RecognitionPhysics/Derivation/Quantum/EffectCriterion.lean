import RecognitionPhysics.Derivation.Quantum.PredictedEffects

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

variable {I J : Type} [Fintype I]
  [DecidableEq I]
  {U : Matrix I I ℂ} {S : J → Matrix I I ℂ}

open SharpDephasing

/-- If the symmetry condition fails, a two-block dephasing followed by
the specified unitary passes the predicted effects exactly but destroys
the cross block. This works for every proposed unitary. -/
theorem predicted_obstruction [Nonempty I] {read : (Bool × I × I → ℂ) → ℝ}
    (hr : ReadLaw read) (hs : Sharp S) (hm : ¬ ScalarJointCommutant S)
    (hu : Uᴴ * U = 1) (a c : J → ℝ) (hc : ∀ j, c j ≠ 0) :
    ∃ D : Bool → Matrix I I ℂ, KrausTracePreserving D ∧
      BranchData read D S (predicted U S) a c (fun j => |c j|) ∧ ¬ FullRecoveryTarget D := by
  obtain ⟨P,hP,hp,hz,ho,he⟩ := common_eigenspace hs.hermitian hm
  let D := fun b => U * dephase P b
  have hD : KrausTracePreserving D := by
    have h (b : Bool) : (D b)ᴴ * D b = (dephase P b)ᴴ * dephase P b := by
      dsimp only [D]
      rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
    unfold KrausTracePreserving
    simp only [h]
    exact dephase_preserving hP hp
  refine ⟨D,hD,(branch_iff hr hD hs _ _ _).mpr ?_,?_⟩
  · intro j
    refine ⟨hc j,_,(singleton_access (predicted_effect hu hs j)).mpr rfl,?_⟩
    intro b
    have hd : dephase P b * S j = S j * dephase P b := by
      cases b <;> simp [dephase,Matrix.sub_mul,Matrix.mul_sub,he j]
    have hf : dephase P b * positiveProjection (S j) =
        positiveProjection (S j) * dephase P b := by
      simp only [positiveProjection,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
        Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hd]
    dsimp only [D]
    rw [Matrix.mul_assoc _ Uᴴ,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,hf]
  · intro hrec
    obtain ⟨T,hT⟩ := (recovery_iff_unitary D hD).mp hrec
    apply dephase_irreversible hP hp hz ho
    apply Implements.recovers (U := Uᴴ * T)
    apply implements_of_report
    · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc U,Matrix.mul_eq_one_comm.mp hu,Matrix.one_mul,hT.1]
    intro X
    have h := congrArg (fun M => Uᴴ * M * U) (hT.2.2.1 X)
    dsimp only at h
    have h₁ : krausReport D X = U * krausReport (dephase P) X * Uᴴ := by
      simp only [krausReport,D,Matrix.sum_mul,Matrix.mul_sum,conjTranspose_mul,Matrix.mul_assoc]
    rw [h₁,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
      Matrix.mul_one] at h
    rw [h,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- Already among channels with two Kraus operators, the scalar
joint commutant is exactly what makes these tests decisive. -/
theorem fixed_criterion [Nonempty I] {read : (Bool × I × I → ℂ) → ℝ}
    (hr : ReadLaw read) (hs : Sharp S) (hu : Uᴴ * U = 1) (a c : J → ℝ)
    (hc : ∀ j, c j ≠ 0) :
    ScalarJointCommutant S ↔
      ∀ D : Bool → Matrix I I ℂ, KrausTracePreserving D →
        BranchData read D S (predicted U S) a c (fun j => |c j|) → Implements D U := by
  constructor
  · exact fun hm _ hk => (anchored_iff hr hk hu hs hm a c hc).mp
  · intro h
    by_contra hm
    obtain ⟨D,hk,hd,hf⟩ := predicted_obstruction hr hs hm hu a c hc
    exact hf (h D hk hd).recovers

end
end RecognitionPhysics.Derivation.Quantum.AvailableEffects
