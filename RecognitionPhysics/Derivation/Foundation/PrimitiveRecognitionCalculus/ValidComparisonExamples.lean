import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.ValidComparison
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaReal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaProbability
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.HilbertDisplayCompletion

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace ValidComparisonExamples

noncomputable def realDisplayBridge :
    ValidComparison.Bridge DeltaReal.Protocol ℝ ℝ where
  display := DeltaReal.Protocol.value
  observeNative := DeltaReal.Protocol.value
  observeDisplay := id
  commutes := by intro x; rfl

theorem real_display_valid_iff (x y : DeltaReal.Protocol) :
    ValidComparison.IsValidComparison realDisplayBridge x y ↔ x.value = y.value :=
  ValidComparison.validComparison_iff_native realDisplayBridge x y

noncomputable def probabilityDisplayBridge (N : ℕ) :
    ValidComparison.Bridge (DeltaProbability.Event N) ℚ ℚ where
  display := DeltaProbability.prob
  observeNative := DeltaProbability.prob
  observeDisplay := id
  commutes := by intro E; rfl

theorem probability_display_valid_iff (N : ℕ) (E F : DeltaProbability.Event N) :
    ValidComparison.IsValidComparison (probabilityDisplayBridge N) E F
      ↔ DeltaProbability.prob E = DeltaProbability.prob F :=
  ValidComparison.validComparison_iff_native (probabilityDisplayBridge N) E F

noncomputable def hilbertNormBridge (N : ℕ) :
    ValidComparison.Bridge
      (FRSComplexAmplitude.FRSIAmp N)
      (HilbertDisplayCompletion.FiniteHilbertDisplay N)
      ℝ :=
  HilbertDisplayCompletion.normBridge N

theorem hilbert_display_valid_iff (N : ℕ)
    (ψ φ : FRSComplexAmplitude.FRSIAmp N) :
    ValidComparison.IsValidComparison (hilbertNormBridge N) ψ φ
      ↔ Finset.univ.sum (fun i : Fin (N + 1) => FRSComplexAmplitude.bornWeight ψ i)
        = Finset.univ.sum (fun i : Fin (N + 1) => FRSComplexAmplitude.bornWeight φ i) :=
  ValidComparison.validComparison_iff_native (hilbertNormBridge N) ψ φ

theorem valid_comparison_examples_headline :
    (∀ x y : DeltaReal.Protocol,
        ValidComparison.IsValidComparison realDisplayBridge x y ↔ x.value = y.value)
      ∧ (∀ (N : ℕ) (E F : DeltaProbability.Event N),
          ValidComparison.IsValidComparison (probabilityDisplayBridge N) E F
            ↔ DeltaProbability.prob E = DeltaProbability.prob F)
      ∧ (∀ (N : ℕ) (ψ φ : FRSComplexAmplitude.FRSIAmp N),
          ValidComparison.IsValidComparison (hilbertNormBridge N) ψ φ
            ↔ Finset.univ.sum (fun i : Fin (N + 1) => FRSComplexAmplitude.bornWeight ψ i)
              = Finset.univ.sum (fun i : Fin (N + 1) => FRSComplexAmplitude.bornWeight φ i)) :=
  ⟨real_display_valid_iff, probability_display_valid_iff, hilbert_display_valid_iff⟩

end ValidComparisonExamples
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
