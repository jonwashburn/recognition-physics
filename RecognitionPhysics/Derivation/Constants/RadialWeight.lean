import RecognitionPhysics.Derivation.Constants.NeighborLoad
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResponseWeights

/-!
# A necessary decrease at distance two

On the radius two ball, a sufficiently high exit probability forces some
second shell weight below 37.4 percent of the central weight whenever the
first shell weights are at most the central weight divided by φ.
In particular a geometric extension of that ratio misses the specified
inverse coupling test. Rates may differ between the six directions.
-/

namespace RecognitionPhysics.Derivation.Constants.RadialWeight
noncomputable section
open AlphaGenesis.FiniteBalanceKernel AlphaGenesis.AlphaFiniteBalanceBridgeProbe
open AlphaGenesis.ResponseWeights NativeSphere NeighborLoad LoopRateCalibration
attribute [local instance] sites

variable (d : Data (S := Site))

def FirstBound : Prop := ∀ p ∈ shell origin, phi * d.w p ≤ d.w origin

def Geometric : Prop := ∀ p, d.w p = d.w origin * latticeWeight (l1Distance p.val (0 : Point))

theorem low_second (ha : d.adj = links) (h : FirstBound d)
    (hr : 0.879 ≤ vacuumExitRate d origin) :
    ∃ q : Site, l1Distance q.val (0 : Point) = 2 ∧ d.w q / d.w origin < 0.374 := by
  obtain ⟨e,he,hl⟩ := large d
  obtain ⟨q,hq,hs⟩ := small d e he
  have hq2 := two_steps he hq
  have hu : vacuumExitRate d origin < 1 := by
    have ht := residual d
    linarith [div_pos (pow_pos (d.g_pos origin) 2) (d.w_pos origin)]
  have hk : phi * (d.w e / d.w origin) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (d.w_pos origin), one_mul]
    exact h e he
  rw [ratio d ha e, sum_beyond d e he, ← mul_assoc, ← add_assoc] at hk
  have hcut := EdgeLoad.cutoff hr hu (level_pos d q).le (center d ha) hl hs hk
  refine ⟨q,hq2,?_⟩
  rw [ratio d ha q]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right (smaller d hq2) _)
    (mul_nonneg (sub_nonneg.mpr hu.le) (level_pos d q).le)) hcut

theorem fails_if_floor (ha : d.adj = links) (h : FirstBound d)
    (hf : ∀ q : Site, l1Distance q.val (0 : Point) = 2 → 0.374 ≤ d.w q / d.w origin) :
    vacuumExitRate d origin < 0.879 ∧ ¬ Fits (vacuumExitRate d origin) := by
  have hr : vacuumExitRate d origin < 0.879 := by
    by_contra! hh
    obtain ⟨q,hq,hl⟩ := low_second d ha h hh
    exact (hf q hq).not_gt hl
  refine ⟨hr, fun hfit => ?_⟩
  have hn : 0 ≤ vacuumExitRate d origin := by
    have hp : 0 ≤ near d origin := Finset.sum_nonneg (fun j _ => (level_pos d j).le)
    exact le_trans (mul_nonneg (by linarith : 0 ≤ 1 - vacuumExitRate d origin) hp) (center d ha).le
  linarith [(fit_requires hn hfit).1]

theorem geometric_misses (ha : d.adj = links) (hw : Geometric d) :
    vacuumExitRate d origin < 0.879 ∧ ¬ Fits (vacuumExitRate d origin) := by
  have hp := phi_pos
  apply fails_if_floor d ha
  · intro e he
    have he1 : l1Distance e.val (0 : Point) = 1 :=
      (symmetric _ _).trans ((mem _ _).mp he)
    rw [hw e, he1]
    unfold latticeWeight rho
    apply le_of_eq
    field_simp
  · intro q hq
    rw [hw q, hq, mul_div_cancel_left₀ _ (d.w_pos origin).ne']
    unfold latticeWeight rho
    rw [div_pow, one_pow, le_div_iff₀ (pow_pos hp 2)]
    have hm : phi < 1.62 := by linarith [PhiLadder.phi_bracket_tight.2]
    linarith [show phi ^ 2 < 1.62 ^ 2 by exact pow_lt_pow_left₀ hm hp.le (by decide)]

end
end RecognitionPhysics.Derivation.Constants.RadialWeight

