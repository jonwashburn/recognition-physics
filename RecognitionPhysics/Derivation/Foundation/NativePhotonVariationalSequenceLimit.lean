import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonVariationalSequenceLimit

open Filter
open scoped Topology

theorem tendsto_of_fixed_trial_bounds
    (E : ℝ) (energy trials width error constants : ℕ → ℝ)
    (htrial : Tendsto trials atTop (𝓝 E))
    (hwidth : Tendsto width atTop (𝓝 0))
    (herror : Tendsto error atTop (𝓝 0))
    (hlower : ∀ m, E ≤ energy m + error m)
    (hupper : ∀ j, ∀ᶠ m in atTop, energy m ≤ trials j + width m * constants j) :
    Tendsto energy atTop (𝓝 E) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hsmall := herror.eventually_lt_const (sub_pos.mpr ha)
    filter_upwards [hsmall] with m hm
    linarith [hlower m]
  · intro b hb
    have hmid : E < (E + b) / 2 := by linarith
    obtain ⟨j, hj⟩ := (htrial.eventually_lt_const hmid).exists
    have ht : Tendsto (fun m => width m * constants j) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hwidth.mul_const (constants j)
    have hsmall := ht.eventually_lt_const
      (show 0 < b - trials j by linarith)
    filter_upwards [hupper j, hsmall] with m hm hs
    linarith

end RecognitionPhysics.Derivation.Foundation.NativePhotonVariationalSequenceLimit
