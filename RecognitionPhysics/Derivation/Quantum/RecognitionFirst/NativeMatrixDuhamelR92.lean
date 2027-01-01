import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMatrixDuhamelR92
open scoped Matrix.Norms.Operator Topology ComplexOrder
open Set Filter MeasureTheory
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def expR (G : Mat n) := NormedSpace.exp ℝ G

def curve (G J : Mat n) (q s : ℝ) :=
  expR ((1-s) • G) * expR (s • (G+q • J))

def integrand (G J : Mat n) (q s : ℝ) :=
  expR ((1-s) • G) * J * expR (s • (G+q • J))

theorem curve_derivative (G J : Mat n) (q s : ℝ) :
    HasDerivAt (curve G J q) (q • integrand G J q s) s := by
  have h1 := (hasDerivAt_exp_smul_const G (1-s)).scomp s
    ((hasDerivAt_id s).const_sub 1)
  have h2 := hasDerivAt_exp_smul_const' (G+q • J) s
  convert h1.mul h2 using 1 <;> simp [curve, integrand, expR]
  noncomm_ring

theorem exponential_difference (G J : Mat n) (q : ℝ) :
    expR (G+q • J)-expR G = q • ∫ s in (0:ℝ)..1, integrand G J q s := by
  have hc : Continuous (fun s : ℝ => q • integrand G J q s) := by
    unfold integrand expR
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0:ℝ) 1) => curve_derivative G J q s)
    (hc.intervalIntegrable 0 1)
  simpa [curve, expR, intervalIntegral.integral_smul] using h.symm

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMatrixDuhamelR92
