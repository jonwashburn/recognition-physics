import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable

open Complex
open Filter
open scoped Topology
noncomputable section

open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorRegularizedResidue
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues

def gaussianPlusResidueValue (x t : ℝ) : ℂ :=
  (1 / 4 : ℂ) * Complex.exp (-((polePlus x) ^ 2) / (2 * (t : ℂ)))

def gaussianMinusResidueValue (x t : ℝ) : ℂ :=
  (1 / 4 : ℂ) * Complex.exp (-((poleMinus x) ^ 2) / (2 * (t : ℂ)))

def gaussianPlusResidueExtension (x t : ℝ) : ℂ → ℂ :=
  Function.update (fun z : ℂ => gaussianContourNumerator t z /
    plusDenominatorQuotient x z) (polePlus x) (gaussianPlusResidueValue x t)

def gaussianMinusResidueExtension (x t : ℝ) : ℂ → ℂ :=
  Function.update (fun z : ℂ => gaussianContourNumerator t z /
    minusDenominatorQuotient x z) (poleMinus x) (gaussianMinusResidueValue x t)

@[simp] theorem gaussianPlusResidueExtension_at_pole (x t : ℝ) :
    gaussianPlusResidueExtension x t (polePlus x) = gaussianPlusResidueValue x t := by
  simp [gaussianPlusResidueExtension]

@[simp] theorem gaussianMinusResidueExtension_at_pole (x t : ℝ) :
    gaussianMinusResidueExtension x t (poleMinus x) = gaussianMinusResidueValue x t := by
  simp [gaussianMinusResidueExtension]

theorem gaussianPlusResidueExtension_eq_original {x t z : ℝ} (hz :
    (z : ℂ) ≠ polePlus x) :
    gaussianPlusResidueExtension x t z = gaussianContourNumerator t z /
      plusDenominatorQuotient x z := by
  simp [gaussianPlusResidueExtension, hz]

theorem gaussianMinusResidueExtension_eq_original {x t z : ℝ} (hz :
    (z : ℂ) ≠ poleMinus x) :
    gaussianMinusResidueExtension x t z = gaussianContourNumerator t z /
      minusDenominatorQuotient x z := by
  simp [gaussianMinusResidueExtension, hz]

theorem continuousAt_gaussianPlusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    ContinuousAt (gaussianPlusResidueExtension x t) (polePlus x) := by
  unfold gaussianPlusResidueExtension
  rw [continuousAt_update_same]
  exact tendsto_gaussian_plus_residue hx ht

theorem continuousAt_gaussianMinusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    ContinuousAt (gaussianMinusResidueExtension x t) (poleMinus x) := by
  unfold gaussianMinusResidueExtension
  rw [continuousAt_update_same]
  exact tendsto_gaussian_minus_residue hx ht

theorem tendsto_gaussianPlusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    Tendsto (gaussianPlusResidueExtension x t) (𝓝 (polePlus x))
      (𝓝 (gaussianPlusResidueValue x t)) := by
  simpa only [gaussianPlusResidueExtension_at_pole] using
    (continuousAt_gaussianPlusResidueExtension hx ht).tendsto

theorem tendsto_gaussianMinusResidueExtension {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    Tendsto (gaussianMinusResidueExtension x t) (𝓝 (poleMinus x))
      (𝓝 (gaussianMinusResidueValue x t)) := by
  simpa only [gaussianMinusResidueExtension_at_pole] using
    (continuousAt_gaussianMinusResidueExtension hx ht).tendsto

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRemovable
