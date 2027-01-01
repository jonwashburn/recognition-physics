import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.FRSCarrier
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaAmplitude

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace FRSComplexAmplitude

structure FRSIExpr where
  re : FRSCarrier.FRSExpr
  im : FRSCarrier.FRSExpr
  deriving DecidableEq, Repr

noncomputable def eval : FRSIExpr → ℂ :=
  fun z => ⟨FRSCarrier.eval z.re, FRSCarrier.eval z.im⟩

theorem eval_re (z : FRSIExpr) : (eval z).re = FRSCarrier.eval z.re := rfl

theorem eval_im (z : FRSIExpr) : (eval z).im = FRSCarrier.eval z.im := rfl

theorem eval_re_mem (z : FRSIExpr) : (eval z).re ∈ MinimalField.rsField := by
  simpa [eval] using FRSCarrier.eval_mem z.re

theorem eval_im_mem (z : FRSIExpr) : (eval z).im ∈ MinimalField.rsField := by
  simpa [eval] using FRSCarrier.eval_mem z.im

abbrev FRSIAmp (N : ℕ) := Fin (N + 1) → FRSIExpr

noncomputable def displayAmp {N : ℕ} (ψ : FRSIAmp N) : DeltaAmplitude.ComplexAmp N :=
  fun i => eval (ψ i)

noncomputable def bornWeight {N : ℕ} (ψ : FRSIAmp N) (i : Fin (N + 1)) : ℝ :=
  FRSCarrier.eval (ψ i).re ^ 2 + FRSCarrier.eval (ψ i).im ^ 2

theorem display_bornWeight_eq {N : ℕ} (ψ : FRSIAmp N) (i : Fin (N + 1)) :
    DeltaAmplitude.complexBornWeight (displayAmp ψ) i = bornWeight ψ i := by
  rfl

theorem display_normSq_eq {N : ℕ} (ψ : FRSIAmp N) :
    DeltaAmplitude.complexNormSq (displayAmp ψ)
      = Finset.univ.sum (fun i : Fin (N + 1) => bornWeight ψ i) := by
  rfl

theorem bornWeight_nonneg {N : ℕ} (ψ : FRSIAmp N) (i : Fin (N + 1)) :
    0 ≤ bornWeight ψ i := by
  unfold bornWeight
  nlinarith [sq_nonneg (FRSCarrier.eval (ψ i).re), sq_nonneg (FRSCarrier.eval (ψ i).im)]

def Normalized {N : ℕ} (ψ : FRSIAmp N) : Prop :=
  Finset.univ.sum (fun i : Fin (N + 1) => bornWeight ψ i) = 1

theorem normalized_iff_display {N : ℕ} (ψ : FRSIAmp N) :
    Normalized ψ ↔ DeltaAmplitude.ComplexNormalized (displayAmp ψ) := by
  unfold Normalized DeltaAmplitude.ComplexNormalized
  rw [display_normSq_eq]

theorem frsi_amplitude_headline (N : ℕ) :
    (∀ ψ : FRSIAmp N, ∀ i : Fin (N + 1), 0 ≤ bornWeight ψ i)
      ∧ (∀ ψ : FRSIAmp N, DeltaAmplitude.complexNormSq (displayAmp ψ)
          = Finset.univ.sum (fun i : Fin (N + 1) => bornWeight ψ i))
      ∧ (∀ ψ : FRSIAmp N, Normalized ψ ↔ DeltaAmplitude.ComplexNormalized (displayAmp ψ))
      ∧ (∀ z : FRSIExpr, (eval z).re ∈ MinimalField.rsField ∧ (eval z).im ∈ MinimalField.rsField) :=
  ⟨bornWeight_nonneg, display_normSq_eq, normalized_iff_display,
    fun z => ⟨eval_re_mem z, eval_im_mem z⟩⟩

end FRSComplexAmplitude
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
