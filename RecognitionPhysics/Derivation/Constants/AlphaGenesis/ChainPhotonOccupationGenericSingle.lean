import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericSingle
open Matrix RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lift_single_apply (U : Matrix ι ι ℂ) (i j : ι) (v : H) :
    lift U (WithLp.toLp 2 (Pi.single j v) : Product ι H) i = U i j • v := by
  rw [lift_apply]
  classical
  simp [Pi.single_apply, apply_ite]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericSingle
