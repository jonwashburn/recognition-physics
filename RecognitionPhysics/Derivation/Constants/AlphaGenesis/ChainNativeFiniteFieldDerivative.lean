import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldDerivative

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_assemble {f : ℝ → ι → E} {v : ι → E} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt (fun s => WithLp.toLp 2 (f s))
      (WithLp.toLp 2 v : PiLp 2 (fun _ : ι => E)) t := by
  have hd : HasDerivAt f v t := hasDerivAt_pi.mpr h
  let L : (ι → E) →L[ℝ] PiLp 2 (fun _ : ι => E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap
  have hL := L.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s => WithLp.toLp 2 (f s)) (WithLp.toLp 2 v) t at hL
  exact hL

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldDerivative
