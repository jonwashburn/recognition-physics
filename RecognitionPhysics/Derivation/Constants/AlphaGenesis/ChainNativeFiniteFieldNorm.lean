import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldLift

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldLift

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem isometryLift_norm_map (U : E ≃ₗᵢ[ℂ] E) (x : Coordinates ι E) :
    ‖isometryLift U x‖ = ‖x‖ := by
  exact (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ι => U)).norm_map x

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldLift
