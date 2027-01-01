import RecognitionPhysics.Derivation.Foundation.MaximalForcing.ForcingClosure

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

structure IndependenceWitness (U : ClaimUniverse.{u})
    (C : RealityClaim U.Realization) where
  yes_model : U.Realization
  no_model : U.Realization
  yes_admissible : yes_model ∈ U.admissibility.admissible
  no_admissible : no_model ∈ U.admissibility.admissible
  yes_holds : C.holds yes_model
  no_fails : ¬ C.holds no_model

theorem independent_of_witness {U : ClaimUniverse.{u}}
    {C : RealityClaim U.Realization}
    (W : IndependenceWitness U C) :
    Independent U.admissibility.admissible C := by
  exact ⟨W.yes_model, W.no_model, W.yes_admissible, W.no_admissible,
    W.yes_holds, W.no_fails⟩

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
