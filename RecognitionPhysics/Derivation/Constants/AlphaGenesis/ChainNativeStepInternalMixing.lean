import RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeStepInternalMixing

open Matrix
open RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource
open RecognitionPhysics.Derivation.Foundation.NativeSecondInsertionGram

theorem charged_internal_component :
    stepBlock (1,0) (0,0) (0,0) (1,0) = -(1/4 : ℚ) := by
  decide +kernel

theorem charged_branch_not_scalar_identity (a : ℚ) :
    stepBlock (1,0) (0,0) ≠ a • (1 : M16) := by
  intro h
  have he := congrArg (fun M : M16 => M (0,0) (1,0)) h
  dsimp only at he
  rw [charged_internal_component] at he
  norm_num [Matrix.smul_apply, Matrix.one_apply] at he

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeStepInternalMixing
