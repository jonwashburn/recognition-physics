import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeWeylDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

theorem phase_transport
    (W : E →L[ℂ] E) (f g : ℝ → E) (c : ℝ → ℂ)
    (A B : E) (a : ℂ)
    (hf : HasDerivAt f (Complex.I • A) 0)
    (hg : HasDerivAt g (Complex.I • B) 0)
    (hc : HasDerivAt c (Complex.I * a) 0)
    (hc0 : c 0 = 1)
    (he : ∀ t, g t = c t • W (f t)) :
    B = W (A + a • f 0) := by
  have hw : HasDerivAt (fun t => W (f t)) (W (Complex.I • A)) 0 :=
    (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  have hr := hc.smul hw
  have hderiv : c 0 • W (Complex.I • A) + (Complex.I * a) • W (f 0) =
      Complex.I • W (A + a • f 0) := by
    rw [hc0]
    simp only [map_add, map_smul, smul_add, smul_smul, one_mul]
  have hfun : g = fun t => c t • W (f t) := funext he
  have hr' : HasDerivAt g (Complex.I • W (A + a • f 0)) 0 := by
    rw [hfun]
    exact hr.congr_deriv hderiv
  have hh := congrArg (fun v : E => (-Complex.I) • v) (hg.unique hr')
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hh

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeWeylDerivative
