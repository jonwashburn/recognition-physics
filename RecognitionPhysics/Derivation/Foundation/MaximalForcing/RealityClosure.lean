import RecognitionPhysics.Derivation.Foundation.MaximalForcing.ForcedInvariant

/-!
# Consequence of a supplied classification

A certificate must classify every member of the stated collection.
The argument extracts the corresponding disjunction. It does not
produce an initial certificate for an arbitrary collection.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

structure MaximalClosureCert (P : Primitive) (U : ClaimUniverse.{u}) where
  classifies :
    forall C : RealityClaim U.Realization,
      InClosure P U C -> ClaimClassification U C

theorem maximal_forcing_closure_trichotomy
    {P : Primitive} {U : ClaimUniverse.{u}} (cert : MaximalClosureCert P U)
    (C : RealityClaim U.Realization) (hC : InClosure P U C) :
    Forced U.admissibility.admissible C ∨
    Independent U.admissibility.admissible C ∨
    Selected U.admissibility.admissible C := by
  rcases cert.classifies C hC with h | hw | hs
  · exact Or.inl h
  · exact Or.inr (Or.inl (independent_of_witness hw))
  · exact Or.inr (Or.inr hs)

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
