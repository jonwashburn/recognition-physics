import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaProbability

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace DeltaAmplitude

abbrev Amp (N : ℕ) := Fin (N + 1) → ℝ

abbrev ComplexAmp (N : ℕ) := Fin (N + 1) → ℂ

noncomputable def normSq {N : ℕ} (ψ : Amp N) : ℝ :=
  Finset.univ.sum fun i : Fin (N + 1) => (ψ i)^2

noncomputable def bornWeight {N : ℕ} (ψ : Amp N) (i : Fin (N + 1)) : ℝ :=
  (ψ i)^2

def Normalized {N : ℕ} (ψ : Amp N) : Prop := normSq ψ = 1

theorem bornWeight_nonneg {N : ℕ} (ψ : Amp N) (i : Fin (N + 1)) :
    0 ≤ bornWeight ψ i := by
  unfold bornWeight
  positivity

theorem normSq_nonneg {N : ℕ} (ψ : Amp N) : 0 ≤ normSq ψ := by
  unfold normSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (ψ i))

theorem born_weights_sum_one {N : ℕ} {ψ : Amp N} (hψ : Normalized ψ) :
    Finset.univ.sum (fun i : Fin (N + 1) => bornWeight ψ i) = 1 := by
  simpa [Normalized, normSq, bornWeight] using hψ

def NormPreserving {N : ℕ} (U : Amp N → Amp N) : Prop :=
  ∀ ψ : Amp N, normSq (U ψ) = normSq ψ

theorem normalized_of_normPreserving {N : ℕ} {U : Amp N → Amp N}
    (hU : NormPreserving U) {ψ : Amp N} (hψ : Normalized ψ) : Normalized (U ψ) := by
  unfold Normalized
  rw [hU ψ, hψ]

theorem delta_amplitude_headline (N : ℕ) :
    (∀ ψ : Amp N, ∀ i : Fin (N + 1), 0 ≤ bornWeight ψ i)
      ∧ (∀ ψ : Amp N, Normalized ψ →
          Finset.univ.sum (fun i : Fin (N + 1) => bornWeight ψ i) = 1)
      ∧ (∀ U : Amp N → Amp N, NormPreserving U →
          ∀ ψ : Amp N, Normalized ψ → Normalized (U ψ)) :=
  ⟨bornWeight_nonneg, fun _ hψ => born_weights_sum_one hψ,
    fun _ hU _ hψ => normalized_of_normPreserving hU hψ⟩

noncomputable def complexBornWeight {N : ℕ} (ψ : ComplexAmp N) (i : Fin (N + 1)) : ℝ :=
  (ψ i).re ^ 2 + (ψ i).im ^ 2

noncomputable def complexNormSq {N : ℕ} (ψ : ComplexAmp N) : ℝ :=
  Finset.univ.sum fun i : Fin (N + 1) => complexBornWeight ψ i

def ComplexNormalized {N : ℕ} (ψ : ComplexAmp N) : Prop := complexNormSq ψ = 1

theorem complexBornWeight_nonneg {N : ℕ} (ψ : ComplexAmp N) (i : Fin (N + 1)) :
    0 ≤ complexBornWeight ψ i := by
  unfold complexBornWeight
  nlinarith [sq_nonneg (ψ i).re, sq_nonneg (ψ i).im]

theorem complexNormSq_nonneg {N : ℕ} (ψ : ComplexAmp N) : 0 ≤ complexNormSq ψ := by
  unfold complexNormSq
  exact Finset.sum_nonneg (fun i _ => complexBornWeight_nonneg ψ i)

theorem complex_born_weights_sum_one {N : ℕ} {ψ : ComplexAmp N} (hψ : ComplexNormalized ψ) :
    Finset.univ.sum (fun i : Fin (N + 1) => complexBornWeight ψ i) = 1 := by
  simpa [ComplexNormalized, complexNormSq] using hψ

def ComplexNormPreserving {N : ℕ} (U : ComplexAmp N → ComplexAmp N) : Prop :=
  ∀ ψ : ComplexAmp N, complexNormSq (U ψ) = complexNormSq ψ

theorem complex_normalized_of_normPreserving {N : ℕ} {U : ComplexAmp N → ComplexAmp N}
    (hU : ComplexNormPreserving U) {ψ : ComplexAmp N} (hψ : ComplexNormalized ψ) :
    ComplexNormalized (U ψ) := by
  unfold ComplexNormalized
  rw [hU ψ, hψ]

theorem delta_complex_amplitude_headline (N : ℕ) :
    (∀ ψ : ComplexAmp N, ∀ i : Fin (N + 1), 0 ≤ complexBornWeight ψ i)
      ∧ (∀ ψ : ComplexAmp N, ComplexNormalized ψ →
          Finset.univ.sum (fun i : Fin (N + 1) => complexBornWeight ψ i) = 1)
      ∧ (∀ U : ComplexAmp N → ComplexAmp N, ComplexNormPreserving U →
          ∀ ψ : ComplexAmp N, ComplexNormalized ψ → ComplexNormalized (U ψ)) :=
  ⟨complexBornWeight_nonneg, fun _ hψ => complex_born_weights_sum_one hψ,
    fun _ hU _ hψ => complex_normalized_of_normPreserving hU hψ⟩

end DeltaAmplitude
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
