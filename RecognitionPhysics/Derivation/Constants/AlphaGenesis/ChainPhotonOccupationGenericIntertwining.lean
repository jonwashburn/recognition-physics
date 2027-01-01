import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericIntertwining
open Matrix
open RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift

variable {ι κ H : Type*}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lift_intertwining_chart
    (F : Matrix ι κ ℂ) (B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ)
    (hcols : Fᴴ * F = 1) (hint : B * F = F * C)
    (x : Product κ H) :
    lift Fᴴ (lift B (lift F x)) = lift C x := by
  calc
    lift Fᴴ (lift B (lift F x)) = lift Fᴴ (lift (B * F) x) :=
      congrArg (lift Fᴴ) (lift_mul_apply B F x)
    _ = lift Fᴴ (lift (F * C) x) := by rw [hint]
    _ = lift (Fᴴ * (F * C)) x := lift_mul_apply Fᴴ (F * C) x
    _ = lift C x := by rw [← Matrix.mul_assoc, hcols, Matrix.one_mul]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericIntertwining
