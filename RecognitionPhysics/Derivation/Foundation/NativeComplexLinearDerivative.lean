import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeComplexLinearDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
local instance : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F

theorem schrodinger_read (L : E →L[ℂ] F) {f : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivAt f ((-Complex.I) • v) t) :
    HasDerivAt (fun s => L (f s)) ((-Complex.I) • L v) t := by
  have hd : HasDerivAt (fun s => L (f s)) (L ((-Complex.I) • v)) t :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  rw [map_smul] at hd
  exact hd

end RecognitionPhysics.Derivation.Foundation.NativeComplexLinearDerivative
