import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaStatus
import RecognitionPhysics.Derivation.Constants.BoltzmannConstant

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace AlphaCorrectionCorrespondenceProbe

open Real (pi log)

noncomputable section

def bareStiffness : ℝ := Constants.phi ^ 5

def kinematicLogCorrection : ℝ := 5 * log Constants.phi

def oneLoopCompactnessCorrection : ℝ := pi

def twoLoopCompactnessCorrection : ℝ :=
  pi + 5 * pi / (24 * bareStiffness)

def twoLoopLatticeInverse (b : ℝ) : ℝ :=
  4 * pi * (b - 1 / 4 - 5 / (96 * b))

def vacuumLoopStiffnessShift (rho : ℝ) : ℝ :=
  Constants.phi * rho ^ 2 / 18

def loopDressedLatticeInverse (rho : ℝ) : ℝ :=
  twoLoopLatticeInverse (bareStiffness + vacuumLoopStiffnessShift rho)

def loopInverseIncrement (rho : ℝ) : ℝ :=
  loopDressedLatticeInverse rho - twoLoopLatticeInverse bareStiffness

def kinematicLatticeNumericalMatch (rho : ℝ) : Prop :=
  loopDressedLatticeInverse rho = AlphaStatus.alphaInvKinematic

theorem kinematicLogCorrection_lt_oneLoopCompactnessCorrection :
    kinematicLogCorrection < oneLoopCompactnessCorrection := by
  have hlog : Real.log Constants.phi < (0.5 : ℝ) := BoltzmannConstant.k_R_lt_half
  have hpi := Real.pi_gt_d6
  unfold kinematicLogCorrection oneLoopCompactnessCorrection
  linarith

theorem oneLoopCompactnessCorrection_lt_twoLoopCompactnessCorrection :
    oneLoopCompactnessCorrection < twoLoopCompactnessCorrection := by
  have hbeta : 0 < bareStiffness := pow_pos Constants.phi_pos 5
  have hterm : 0 < 5 * Real.pi / (24 * bareStiffness) := by
    apply div_pos
    · exact mul_pos (by norm_num) Real.pi_pos
    · exact mul_pos (by norm_num) hbeta
  unfold oneLoopCompactnessCorrection twoLoopCompactnessCorrection
  linarith

theorem kinematicLogCorrection_lt_twoLoopCompactnessCorrection :
    kinematicLogCorrection < twoLoopCompactnessCorrection :=
  lt_trans kinematicLogCorrection_lt_oneLoopCompactnessCorrection
    oneLoopCompactnessCorrection_lt_twoLoopCompactnessCorrection

theorem twoLoopLatticeInverse_at_bareStiffness :
    twoLoopLatticeInverse bareStiffness =
      4 * pi * bareStiffness - twoLoopCompactnessCorrection := by
  change 4 * pi * (Constants.phi ^ 5 - 1 / 4 -
      5 / (96 * Constants.phi ^ 5)) =
    4 * pi * Constants.phi ^ 5 -
      (pi + 5 * pi / (24 * Constants.phi ^ 5))
  have hb : (Constants.phi ^ 5 : ℝ) ≠ 0 :=
    ne_of_gt (pow_pos Constants.phi_pos 5)
  field_simp [hb]
  <;> ring

theorem alphaInvKinematic_as_bare_minus_log :
    AlphaStatus.alphaInvKinematic =
      4 * pi * bareStiffness - kinematicLogCorrection := rfl

theorem unlooped_lattice_value_lt_kinematic :
    twoLoopLatticeInverse bareStiffness < AlphaStatus.alphaInvKinematic := by
  rw [twoLoopLatticeInverse_at_bareStiffness,
    alphaInvKinematic_as_bare_minus_log]
  linarith [kinematicLogCorrection_lt_twoLoopCompactnessCorrection]

theorem twoLoopLatticeInverse_shift_formula {b delta : ℝ}
    (hb : b ≠ 0) (hbd : b + delta ≠ 0) :
    twoLoopLatticeInverse (b + delta) - twoLoopLatticeInverse b =
      4 * pi * delta * (1 + 5 / (96 * b * (b + delta))) := by
  unfold twoLoopLatticeInverse
  field_simp [hb, hbd]
  <;> ring

theorem loopInverseIncrement_exact (rho : ℝ) :
    loopInverseIncrement rho =
      4 * pi * vacuumLoopStiffnessShift rho *
        (1 + 5 /
          (96 * bareStiffness *
            (bareStiffness + vacuumLoopStiffnessShift rho))) := by
  have hb : (0 : ℝ) < bareStiffness := pow_pos Constants.phi_pos 5
  have hbd :
      (0 : ℝ) < bareStiffness + vacuumLoopStiffnessShift rho := by
    have hshift : 0 ≤ vacuumLoopStiffnessShift rho := by
      unfold vacuumLoopStiffnessShift
      exact div_nonneg
        (mul_nonneg (le_of_lt Constants.phi_pos) (sq_nonneg rho))
        (by norm_num)
    linarith
  unfold loopInverseIncrement loopDressedLatticeInverse
  exact twoLoopLatticeInverse_shift_formula (ne_of_gt hb) (ne_of_gt hbd)

theorem kinematicLatticeNumericalMatch_iff_exact_compensation (rho : ℝ) :
    kinematicLatticeNumericalMatch rho ↔
      loopInverseIncrement rho =
        twoLoopCompactnessCorrection - kinematicLogCorrection := by
  unfold kinematicLatticeNumericalMatch
  constructor
  · intro hmatch
    have hsub := congrArg
      (fun x : ℝ => x - twoLoopLatticeInverse bareStiffness) hmatch
    change loopDressedLatticeInverse rho - twoLoopLatticeInverse bareStiffness =
      AlphaStatus.alphaInvKinematic - twoLoopLatticeInverse bareStiffness at hsub
    change loopInverseIncrement rho =
      twoLoopCompactnessCorrection - kinematicLogCorrection
    unfold loopInverseIncrement
    rw [twoLoopLatticeInverse_at_bareStiffness,
      alphaInvKinematic_as_bare_minus_log] at hsub
    rw [twoLoopLatticeInverse_at_bareStiffness]
    linarith
  · intro hcomp
    change loopDressedLatticeInverse rho -
        twoLoopLatticeInverse bareStiffness =
      twoLoopCompactnessCorrection - kinematicLogCorrection at hcomp
    rw [twoLoopLatticeInverse_at_bareStiffness] at hcomp
    rw [alphaInvKinematic_as_bare_minus_log]
    linarith

theorem exact_compensation_is_positive :
    0 < twoLoopCompactnessCorrection - kinematicLogCorrection :=
  sub_pos.mpr kinematicLogCorrection_lt_twoLoopCompactnessCorrection

theorem numerical_match_requires_positive_loop_increment {rho : ℝ}
    (hmatch : kinematicLatticeNumericalMatch rho) :
    0 < loopInverseIncrement rho := by
  rw [kinematicLatticeNumericalMatch_iff_exact_compensation rho] at hmatch
  rw [hmatch]
  exact exact_compensation_is_positive

def kinematicLatticePhysicalCrosswalkSpec
    (nativeExitRateLaw : ℝ → Prop)
    (samePhysicalResponseAtZeroMomentum : ℝ → Prop) : Prop :=
  ∃ rho : ℝ,
    0 ≤ rho ∧ rho ≤ 1 ∧
    nativeExitRateLaw rho ∧
    samePhysicalResponseAtZeroMomentum rho ∧
    kinematicLatticeNumericalMatch rho

end
end AlphaCorrectionCorrespondenceProbe
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
