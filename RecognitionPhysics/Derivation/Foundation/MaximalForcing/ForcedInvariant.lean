import RecognitionPhysics.Derivation.Foundation.MaximalForcing.IndependenceWitness

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

inductive ClaimClassification (U : ClaimUniverse.{u})
    (C : RealityClaim U.Realization) : Prop where

  | forced : Forced U.admissibility.admissible C -> ClaimClassification U C

  | independent : IndependenceWitness U C -> ClaimClassification U C

  | selected : Selected U.admissibility.admissible C -> ClaimClassification U C

structure ForcedInvariant (P : Primitive) (U : ClaimUniverse.{u}) where
  claim : RealityClaim U.Realization
  in_closure : InClosure P U claim
  forced : Forced U.admissibility.admissible claim

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
