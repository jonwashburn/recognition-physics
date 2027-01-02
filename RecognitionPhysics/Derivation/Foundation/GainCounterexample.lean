import RecognitionPhysics.Derivation.Foundation.SharedCalibration

namespace RecognitionPhysics.Derivation.Foundation.GainCounterexample

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost CalibrationBand SharedCalibration

def bent (a b x : ℝ) : ℝ := max (a * Jcost x) (b * Jcost x - (b - a) / 4)

theorem bent_continuous (a b : ℝ) : ContinuousOn (bent a b) (Set.Ioi 0) :=
  (continuousOn_const.mul jcost_continuousOn).sup
    ((continuousOn_const.mul jcost_continuousOn).sub continuousOn_const)

theorem bent_reciprocal (a b x : ℝ) : bent a b x⁻¹ = bent a b x := by
  have h : Jcost x⁻¹ = Jcost x := by simp only [Jcost, inv_inv, add_comm]
  simp only [bent, h]

theorem bent_ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Ordered (bent a b) := by
  have h {x y : ℝ} (he : Jcost x ≤ Jcost y) : bent a b x ≤ bent a b y :=
    max_le_max (mul_le_mul_of_nonneg_left he ha.le)
      (sub_le_sub (mul_le_mul_of_nonneg_left he hb.le) le_rfl)
  exact ⟨fun x y hx hxy hy => h (cost_ordered.1 x y hx hxy hy),
    fun x y hx hxy => h (cost_ordered.2 x y hx hxy)⟩

theorem incompatible {a b : ℝ} (hab : a < b) : ¬ CompatiblePairs (bent a b) 0 := by
  intro h
  have hp := h 4 2 (by norm_num) (by norm_num)
  have h₂ : Jcost 2 = 1 / 4 := by norm_num [Jcost]
  have h₄ : Jcost 4 = 9 / 8 := by norm_num [Jcost]
  simp only [bent, h₂, h₄, sub_zero, add_zero] at hp
  rw [max_eq_right (by linarith : a * (9 / 8) ≤ b * (9 / 8) - (b - a) / 4),
    max_eq_left (by linarith : b * (1 / 4) - (b - a) / 4 ≤ a * (1 / 4))] at hp
  linarith

/-- For every nontrivial reference interval even a continuous, symmetric and
    ordered report may require incompatible calibrations at counts 4 and 2. -/
theorem varying_without_shared {L U : ℝ} (hL : 0 < L) (ho : L < U) :
    ∃ F, ContinuousOn F (Set.Ioi 0) ∧ (∀ x, F x⁻¹ = F x) ∧ Ordered F ∧
      Varying F L U 0 ∧ ¬ ∃ κ ∈ Set.Icc L U, Within F κ 0 := by
  have hu := hL.trans ho
  have hs : (2 : ℝ) / U < 2 / L := (div_lt_div_iff₀ hu hL).2 (by linarith)
  have h := bent_ordered (show 0 < 2 / U by positivity) (show 0 < 2 / L by positivity)
  refine ⟨bent (2 / U) (2 / L), bent_continuous _ _, bent_reciprocal _ _, h, ?_, ?_⟩
  · apply (varying_iff hL ho.le le_rfl (ordered_bracketed h)).2
    intro x hx
    rw [Band, sub_zero, add_zero, bent]
    refine ⟨le_max_left _ _, max_le ?_ ?_⟩
    · exact mul_le_mul_of_nonneg_right hs.le (cost_nonneg hx)
    · linarith
  · exact fun he => incompatible hs ((shared_iff hL ho.le le_rfl (ordered_bracketed h)).1 he).2

end

end RecognitionPhysics.Derivation.Foundation.GainCounterexample
