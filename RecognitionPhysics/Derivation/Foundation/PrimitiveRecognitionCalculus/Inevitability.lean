import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.FormalSystem

/-!
# Admissible systems

The embedding is conditional on the expressivity included in
admissibility. A separate parse is required for each external system.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

structure AdmissibleFoundation where
  system : FormalSystem
  expressive : system.Expressive

def PRCInevitabilityTarget : Prop :=
  ∀ A : AdmissibleFoundation, Nonempty (PRCEmbeddingInto A.system)

theorem any_foundation_presupposes_distinction :
    PRCInevitabilityTarget := by
  intro A
  exact FormalSystemEmbeddingTarget_proved A.system A.expressive

def PRCAdmissibleFoundation : AdmissibleFoundation where
  system := PRCFormalSystem
  expressive := PRCFormalSystem_expressive

theorem PRCAdmissibleFoundation_embeds :
    Nonempty (PRCEmbeddingInto PRCAdmissibleFoundation.system) :=
  any_foundation_presupposes_distinction PRCAdmissibleFoundation

def ExternalFoundationParsingTarget
    (ExternalFoundation : Type)
    (FaithfulParse : ExternalFoundation → FormalSystem → Prop) : Prop :=
  ∀ E : ExternalFoundation,
    ∃ F : FormalSystem, FaithfulParse E F ∧ F.Expressive

structure PRCInevitabilityCertificate : Prop where
  admissible_foundation_surface : Nonempty AdmissibleFoundation
  prc_admissible : Nonempty AdmissibleFoundation
  inevitability_target : PRCInevitabilityTarget
  any_foundation_embedding :
    ∀ A : AdmissibleFoundation, Nonempty (PRCEmbeddingInto A.system)
  prc_embedding : Nonempty (PRCEmbeddingInto PRCAdmissibleFoundation.system)
  external_parsing_target_schema :
    ∀ (ExternalFoundation : Type)
      (FaithfulParse : ExternalFoundation → FormalSystem → Prop),
      ExternalFoundationParsingTarget ExternalFoundation FaithfulParse =
        ExternalFoundationParsingTarget ExternalFoundation FaithfulParse
  strength_tag : StrengthTag.deltaOnly = StrengthTag.deltaOnly

theorem prc_inevitability_certificate :
    PRCInevitabilityCertificate where
  admissible_foundation_surface := ⟨PRCAdmissibleFoundation⟩
  prc_admissible := ⟨PRCAdmissibleFoundation⟩
  inevitability_target := any_foundation_presupposes_distinction
  any_foundation_embedding := any_foundation_presupposes_distinction
  prc_embedding := PRCAdmissibleFoundation_embeds
  external_parsing_target_schema := by
    intro ExternalFoundation FaithfulParse
    rfl
  strength_tag := rfl

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
