import RecognitionPhysics.Physics.FineStructure
import RecognitionPhysics.Derivation.Constants.ExternalAnchors

namespace RecognitionPhysics.Derivation.Constants.FineStructureJointFit

open RecognitionPhysics.Physics.FineStructure

noncomputable section

theorem same_input : alphaInvMeasured = ExternalAnchors.alpha_inv_CODATA := by
  norm_num [alphaInvMeasured, ExternalAnchors.alpha_inv_CODATA]

theorem exact_center_iff (K ask : ℝ) :
    alphaInvAtRest (lightAtCell K) ask = alphaInvMeasured ↔ 8 * K = ask := by
  unfold alphaInvAtRest carrySlope lightAtCell lightCount
  norm_num
  constructor <;> intro h <;> linarith

theorem error_transfer (x ask σ n : ℝ) :
    |alphaInvAtRest x ask - alphaInvMeasured| ≤ n * (σ / carrySlope) ↔
      |x - ask| ≤ n * σ := by
  have hp : 0 < carrySlope := by norm_num [carrySlope]
  rw [alphaInvAtRest, add_sub_cancel_left, abs_div, abs_of_pos hp, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hp]

def JointFit (K n : ℝ) : Prop :=
  |alphaInvAtRest (lightAtCell K) photonAskV192First - alphaInvMeasured| ≤
    n * alphaInvSigmaV192First ∧
  |alphaInvAtRest (lightAtCell K) photonAskV192Second - alphaInvMeasured| ≤
    n * alphaInvSigmaV192Second

theorem joint_iff (K n : ℝ) :
    JointFit K n ↔
      |8 * K - photonAskV192First| ≤ n * photonSigmaV192First ∧
      |8 * K - photonAskV192Second| ≤ n * photonSigmaV192Second := by
  rw [JointFit, alphaInvSigmaV192First, alphaInvSigmaV192Second, error_transfer, error_transfer]
  norm_num [lightAtCell, lightCount]

theorem unit_width_iff (K : ℝ) : JointFit K 1 ↔ 1.040489565 ≤ K ∧ K ≤ 1.040581455 := by
  rw [joint_iff, abs_le, abs_le]
  unfold photonAskV192First photonAskV192Second photonSigmaV192First photonSigmaV192Second
  constructor
  · rintro ⟨⟨_, h1⟩, h2, _⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem stated_input_fails : ¬ JointFit longWaveV11 1 := by
  rw [unit_width_iff]
  norm_num [longWaveV11]

def bestWidth : ℝ :=
  (photonAskV192Second - photonAskV192First) /
    (photonSigmaV192First + photonSigmaV192Second)

def bestInput : ℝ := (photonAskV192First + bestWidth * photonSigmaV192First) / 8

theorem sharp_joint_fit (K : ℝ) : JointFit K bestWidth ↔ K = bestInput := by
  rw [joint_iff, abs_le, abs_le]
  unfold bestInput bestWidth photonAskV192First photonAskV192Second
    photonSigmaV192First photonSigmaV192Second
  constructor
  · rintro ⟨⟨_, h1⟩, h2, _⟩
    linarith
  · intro h
    rw [h]
    norm_num

theorem least_joint_width :
    IsLeast {n : ℝ | ∃ K : ℝ, JointFit K n} bestWidth := by
  refine ⟨⟨bestInput, (sharp_joint_fit _).mpr rfl⟩, ?_⟩
  rintro n ⟨K, h⟩
  rw [joint_iff, abs_le, abs_le] at h
  rcases h with ⟨⟨_, h1⟩, h2, _⟩
  unfold bestWidth
  unfold photonAskV192First photonAskV192Second photonSigmaV192First photonSigmaV192Second at *
  linarith

theorem optimum_intervals :
    (0.36132 < bestWidth ∧ bestWidth < 0.36133) ∧
    (1.04053559 < bestInput ∧ bestInput < 1.04053560) := by
  norm_num [bestInput, bestWidth, photonAskV192First, photonAskV192Second, photonSigmaV192First,
    photonSigmaV192Second]

end

end RecognitionPhysics.Derivation.Constants.FineStructureJointFit
