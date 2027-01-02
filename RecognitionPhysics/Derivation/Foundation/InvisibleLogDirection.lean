import RecognitionPhysics.Derivation.Foundation.GeometricMidpoints

/-! The logarithms of count ratios span a countable rational subspace.
A nonzero rational linear functional can therefore vanish on every one of them.
This existence argument uses classical choice. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

theorem invisible_functional :
    ∃ A : ℝ →ₗ[ℚ] ℚ, A ≠ 0 ∧ ∀ q : ℚ, A (Real.log q) = 0 := by
  let f : ℚ → ℝ := fun q => Real.log q
  let V := Submodule.span ℚ (Set.range f)
  have hp : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hs : (Set.range (Finsupp.linearCombination ℚ f)) = Set.univ := by
      change (↑(LinearMap.range (Finsupp.linearCombination ℚ f)) : Set ℝ) = _
      rw [Finsupp.range_linearCombination]
      change (↑V : Set ℝ) = _
      rw [h]
      rfl
    exact Set.not_countable_univ (hs ▸ Set.countable_range (Finsupp.linearCombination ℚ f))
  obtain ⟨A, ha, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hp inferInstance
  refine ⟨A, ha, ?_⟩
  intro q
  have hz : A (f q) ∈ V.map A := ⟨f q, Submodule.subset_span (Set.mem_range_self q), rfl⟩
  rw [hzero] at hz
  exact hz

def hiddenReport (A : ℝ →ₗ[ℚ] ℚ) (x : ℝ) : ℝ := Jcost x + |(A (Real.log x) : ℝ)|

theorem hidden_exact {A : ℝ →ₗ[ℚ] ℚ} (hz : ∀ q : ℚ, A (Real.log q) = 0) :
    ReportsNativeLinear (hiddenReport A) 2 := by
  intro a b ha hb
  have h := hz ((a : ℚ) / b)
  push_cast at h
  rw [hiddenReport, h, Rat.cast_zero, abs_zero, add_zero]
  exact jcost_reports a b ha hb

theorem hidden_symmetric (A : ℝ →ₗ[ℚ] ℚ) (x : ℝ) :
    hiddenReport A x⁻¹ = hiddenReport A x := by
  simp only [hiddenReport, Jcost, inv_inv, Real.log_inv, map_neg, Rat.cast_neg, abs_neg,
    add_comm x x⁻¹]

theorem hidden_midpoint (A : ℝ →ₗ[ℚ] ℚ) : Midpoint (hiddenReport A) 0 := by
  intro u v
  have havg : (A ((u + v) / 2) : ℝ) = ((A u : ℝ) + A v) / 2 := by
    have h := map_add A ((u + v) / 2) ((u + v) / 2)
    rw [show (u + v) / 2 + (u + v) / 2 = u + v by ring, map_add] at h
    have hh := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at hh
    linarith
  simp only [hiddenReport, Real.log_exp, havg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [cost_midpoint u v, abs_add_le (A u : ℝ) (A v : ℝ)]

theorem hidden_differs {A : ℝ →ₗ[ℚ] ℚ} (ha : A ≠ 0) :
    ∃ x, 0 < x ∧ Jcost x < hiddenReport A x := by
  obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  have hp : 0 < |(A u : ℝ)| := abs_pos.mpr (by exact_mod_cast hu)
  refine ⟨Real.exp u, Real.exp_pos _, ?_⟩
  rw [hiddenReport, Real.log_exp]
  linarith

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
