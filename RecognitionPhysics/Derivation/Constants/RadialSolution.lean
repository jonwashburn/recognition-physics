import RecognitionPhysics.Derivation.Constants.RadialWeight
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability

/-!
# The geometric choice has a positive solution

Here the shell index is distance from the center. Interpreting that
distance as the argument of the response weight is an additional premise.
For every positive central weight the finite balance problem has a unique
positive solution. The geometric law misses the supplied target.
-/

namespace RecognitionPhysics.Derivation.Constants.RadialSolution
noncomputable section

open AlphaGenesis.FiniteBalanceKernel AlphaGenesis.FiniteBalanceSolvability
open AlphaGenesis.ResponseWeights AlphaGenesis.AlphaFiniteBalanceBridgeProbe
open NativeSphere RadialWeight LoopRateCalibration
attribute [local instance] sites

def weights (w : ℝ) (q : Site) : ℝ := w * latticeWeight (l1Distance q.val (0 : Point))

theorem center (w : ℝ) : weights w origin = w := by
  simp [weights, origin, l1Distance, latticeWeight]

theorem geometric (w : ℝ) (d : Data (S := Site)) (hd : d.w = weights w) :
    Geometric d := by
  intro q
  rw [hd, center]
  rfl

theorem solution (w : ℝ) (hw : 0 < w) :
    ∃ d : Data (S := Site), d.adj = links ∧ d.w = weights w ∧
      (∀ g : Site → ℝ, PositiveBalance links (weights w) g → g = d.g) ∧
      vacuumExitRate d origin < 0.879 ∧ ¬ Fits (vacuumExitRate d origin) := by
  letI : Nonempty Site := ⟨origin⟩
  have ha (i j : Site) : 0 ≤ links i j := by
    unfold links
    split <;> norm_num
  have hs (i j : Site) : links i j = links j i := by
    unfold links
    rw [symmetric i.val j.val]
  have hd (i : Site) : links i i = 0 := by simp [links, l1Distance]
  have hp (q : Site) : 0 < weights w q := by
    unfold weights latticeWeight rho
    exact mul_pos hw (pow_pos (one_div_pos.mpr phi_pos) _)
  let d := data links (weights w) ha hs hd hp
  refine ⟨d, rfl, rfl, data_g_unique links (weights w) ha hs hd hp, ?_⟩
  exact geometric_misses d rfl (geometric w d rfl)

end
end RecognitionPhysics.Derivation.Constants.RadialSolution

