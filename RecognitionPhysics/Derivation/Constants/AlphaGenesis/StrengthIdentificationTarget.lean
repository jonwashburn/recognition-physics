import RecognitionPhysics.Derivation.Constants.AlphaGenesis.CouplingNormalizationOrbit

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace StrengthIdentificationTarget
open CouplingNormalizationOrbit

noncomputable section

def PhysicalAlphaClosureTarget
    (P : GaugeMatterParams → Prop) (alphaAtScale : ℝ) : Prop :=
  OrbitInvariant P ∧ (∃ p, P p) ∧
  IdentifiesOnParams P physicalStrength ∧
  (∀ p, P p → alphaAtScale = physicalStrength p / (4 * Real.pi))

end
end StrengthIdentificationTarget
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
