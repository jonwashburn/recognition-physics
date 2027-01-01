import Mathlib
import RecognitionPhysics.Derivation.Measurement.C2ABridge
import RecognitionPhysics.Derivation.Measurement.TwoBranchGeodesic

namespace RecognitionPhysics.Derivation
namespace Verification
namespace TwoOutcomeBorn

open RecognitionPhysics.Derivation.Measurement
open Real

noncomputable def C_cos (rot : TwoBranchRotation) : ℝ :=
  -2 * Real.log (Real.cos rot.θ_s)

noncomputable def C_sin (rot : TwoBranchRotation) : ℝ :=
  Measurement.pathAction (Measurement.pathFromRotation rot)

noncomputable def P_cos (rot : TwoBranchRotation) : ℝ :=
  Real.exp (- C_cos rot) /
    (Real.exp (- C_cos rot) + Real.exp (- C_sin rot))

noncomputable def P_sin (rot : TwoBranchRotation) : ℝ :=
  Real.exp (- C_sin rot) /
    (Real.exp (- C_cos rot) + Real.exp (- C_sin rot))

lemma exp_neg_C_cos_eq (rot : TwoBranchRotation) :
    Real.exp (- C_cos rot) = Measurement.complementAmplitudeSquared rot := by

  unfold C_cos Measurement.complementAmplitudeSquared
  have hcos_pos : 0 < Real.cos rot.θ_s := by

    refine Real.cos_pos_of_mem_Ioo ?_
    refine ⟨?_, rot.θ_s_bounds.2⟩
    have hpi2 : (0 : ℝ) < Real.pi / 2 := by nlinarith [Real.pi_pos]
    linarith [rot.θ_s_bounds.1, hpi2]
  calc
    Real.exp (-(-2 * Real.log (Real.cos rot.θ_s)))
        = Real.exp (2 * Real.log (Real.cos rot.θ_s)) := by ring_nf
    _ = Real.exp (Real.log ((Real.cos rot.θ_s) ^ 2)) := by
        congr 1
        exact (Real.log_pow (Real.cos rot.θ_s) 2).symm
    _ = (Real.cos rot.θ_s) ^ 2 := Real.exp_log (pow_pos hcos_pos 2)

lemma exp_neg_C_sin_eq (rot : TwoBranchRotation) :
    Real.exp (- C_sin rot) = Measurement.initialAmplitudeSquared rot := by

  have h := Measurement.weight_equals_born rot
  simpa [Measurement.pathWeight, C_sin] using h

theorem P_cos_eq (rot : TwoBranchRotation) :
    P_cos rot = Measurement.complementAmplitudeSquared rot := by
  unfold P_cos
  rw [exp_neg_C_cos_eq rot, exp_neg_C_sin_eq rot]

  simp [Measurement.initialAmplitudeSquared, Measurement.complementAmplitudeSquared,
    Real.cos_sq_add_sin_sq rot.θ_s]

theorem P_sin_eq (rot : TwoBranchRotation) :
    P_sin rot = Measurement.initialAmplitudeSquared rot := by
  unfold P_sin
  rw [exp_neg_C_cos_eq rot, exp_neg_C_sin_eq rot]

  simp [Measurement.initialAmplitudeSquared, Measurement.complementAmplitudeSquared,
    Real.cos_sq_add_sin_sq rot.θ_s]

structure TwoOutcomeBornCert where
  deriving Repr

@[simp] def TwoOutcomeBornCert.verified (_c : TwoOutcomeBornCert) : Prop :=
  ∀ rot : TwoBranchRotation,
    P_cos rot = Measurement.complementAmplitudeSquared rot
      ∧ P_sin rot = Measurement.initialAmplitudeSquared rot

@[simp] theorem TwoOutcomeBornCert.verified_any (c : TwoOutcomeBornCert) :
    TwoOutcomeBornCert.verified c := by
  intro rot
  exact ⟨P_cos_eq rot, P_sin_eq rot⟩

end TwoOutcomeBorn
end Verification
end RecognitionPhysics.Derivation
