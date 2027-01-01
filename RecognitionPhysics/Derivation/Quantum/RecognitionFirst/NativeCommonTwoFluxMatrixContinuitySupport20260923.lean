import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonTwoFluxMatrixContinuitySupport20260923
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
set_option maxHeartbeats 200000
local instance {K : Type*} [Fintype K] [DecidableEq K] :
    CStarAlgebra (Matrix K K ℂ) where

theorem continuous_sqrt_curve {K : Type*} [Fintype K] [DecidableEq K]
    [Nonempty K] (A : ℝ → Matrix K K ℂ) (hA : Continuous A)
    (hpos : ∀ c, 0 ≤ A c) : Continuous (fun c => CFC.sqrt (A c)) := by
  have heq (c : ℝ) : CFC.sqrt (A c) = cfc Real.sqrt (A c) := by
    rw [CFC.sqrt_eq_real_sqrt _ (hpos c), cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  apply continuous_iff_continuousAt.mpr
  intro c
  let R : ℝ := ‖A c‖ + 1
  have hb : ∀ᶠ x in 𝓝 c, ‖A x‖ < R :=
    hA.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [R]; linarith))
  have hs : ∀ᶠ x in 𝓝 c, spectrum ℝ (A x) ⊆ Metric.closedBall 0 R := by
    filter_upwards [hb] with x hx y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (spectrum.norm_le_norm_of_mem hy).trans hx.le
  have hs0 : spectrum ℝ (A c) ⊆ Metric.closedBall 0 R := by
    intro y hy
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (spectrum.norm_le_norm_of_mem hy).trans (by dsimp [R]; linarith : ‖A c‖ ≤ R)
  have hh := Filter.Tendsto.cfc (A := Matrix K K ℂ) (𝕜 := ℝ) (p := IsSelfAdjoint)
    (s := Metric.closedBall 0 R) (isCompact_closedBall 0 R) Real.sqrt
    hA.continuousAt.tendsto hs (Filter.Eventually.of_forall fun x =>
      IsSelfAdjoint.of_nonneg (hpos x)) hs0 (IsSelfAdjoint.of_nonneg (hpos c))
    Real.continuous_sqrt.continuousOn
  simpa only [heq] using hh

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonTwoFluxMatrixContinuitySupport20260923
