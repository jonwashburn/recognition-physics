import RecognitionPhysics.Derivation.Foundation.MaximalForcing.AdmissibleRealization

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

structure ClaimUniverse where
  Realization : Type u
  admissibility : AdmissibilityClass Realization
  claims : Set (RealityClaim Realization)

def ForcingClosure (_P : Primitive) (U : ClaimUniverse.{u}) :
    Set (RealityClaim U.Realization) :=
  U.claims

def InClosure (P : Primitive) (U : ClaimUniverse.{u})
    (C : RealityClaim U.Realization) : Prop :=
  C ∈ ForcingClosure P U

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
