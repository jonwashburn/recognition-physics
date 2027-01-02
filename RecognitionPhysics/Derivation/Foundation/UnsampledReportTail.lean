import RecognitionPhysics.Derivation.Foundation.CountGainResolution

/-! No finite sample controls every positive ratio, even when the report is
continuous, nonnegative, reciprocal and exactly midpoint convex. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

def tailReport (B x : ℝ) : ℝ := max (Jcost x) (2 * Jcost x - B)

theorem tail_midpoint (B : ℝ) : Midpoint (tailReport B) 0 := by
  intro u v
  have h := cost_midpoint u v
  have ha (x : ℝ) : Jcost x ≤ tailReport B x := le_max_left _ _
  have hb (x : ℝ) : 2 * Jcost x - B ≤ tailReport B x := le_max_right _ _
  apply max_le
  · linarith [ha (Real.exp u), ha (Real.exp v)]
  · linarith [hb (Real.exp u), hb (Real.exp v)]

theorem tail_continuous (B : ℝ) : ContinuousOn (tailReport B) (Set.Ioi 0) :=
  jcost_continuousOn.sup ((continuousOn_const.mul jcost_continuousOn).sub continuousOn_const)

theorem finite_counts_insufficient (S : Finset ℚ) :
    ∃ F, Samples F 2 0 S ∧ Midpoint F 0 ∧ BoundedAtBalance F ∧
      ContinuousOn F (Set.Ioi 0) ∧ (∀ x, 0 < x → 0 ≤ F x) ∧ (∀ x, F x⁻¹ = F x) ∧
      (∀ E : ℝ, ∃ q : ℚ, 0 < (q : ℝ) ∧ E < F q - Jcost q) := by
  obtain ⟨r, _, hr⟩ := (insert 1 S).exists_max_image (fun q => Jcost (q : ℝ))
    (Finset.insert_nonempty _ _)
  let B := Jcost r
  have hc := tail_continuous B
  have hb := bounded_of_continuous (F := tailReport B)
    (hc.continuousAt (isOpen_Ioi.mem_nhds (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)))
    (fun _ _ => le_rfl)
  refine ⟨tailReport B, ?_, tail_midpoint B, hb, hc, ?_, ?_, ?_⟩
  · intro q hq _
    have hs : Jcost q ≤ B := hr q (Finset.mem_insert_of_mem hq)
    rw [tailReport, max_eq_left (by linarith)]
    norm_num
  · exact fun x hx => (cost_nonneg hx).trans (le_max_left _ _)
  · intro x
    have h : Jcost x⁻¹ = Jcost x := by simp only [Jcost, inv_inv, add_comm]
    rw [tailReport, h, tailReport]
  · intro E
    obtain ⟨q, hq, hh⟩ := unbounded_cost (E + B)
    refine ⟨q, hq, ?_⟩
    have hs : 2 * Jcost q - B ≤ tailReport B q := le_max_right _ _
    linarith

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
