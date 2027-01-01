import RecognitionPhysics.Derivation.Foundation.NativePhotonMomentumMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAngleCosFibers

open MeasureTheory NativePhotonMomentumMeasure

noncomputable section

instance angleMeasure_noAtoms : NoAtoms angleMeasure where
  measure_singleton x := by
    exact ProbabilityTheory.cond_absolutelyContinuous (measure_singleton x)

theorem cosine_fiber_countable (c : ℝ) :
    ({x : ℝ | Real.cos x = c} : Set ℝ).Countable := by
  by_cases h : ∃ y : ℝ, Real.cos y = c
  · obtain ⟨y, hy⟩ := h
    let plus : ℤ → ℝ := fun n => 2 * (n : ℝ) * Real.pi + y
    let minus : ℤ → ℝ := fun n => 2 * (n : ℝ) * Real.pi - y
    have hc : (Set.range plus ∪ Set.range minus).Countable :=
      (Set.countable_range plus).union (Set.countable_range minus)
    apply hc.mono
    intro x hx
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp (hy.trans hx.symm)
    · exact Or.inl ⟨n, hn.symm⟩
    · exact Or.inr ⟨n, hn.symm⟩
  · have hempty : {x : ℝ | Real.cos x = c} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    simp [hempty]

theorem cosine_ae_ne (c : ℝ) : ∀ᵐ x ∂angleMeasure, Real.cos x ≠ c := by
  simpa only [Set.mem_setOf_eq] using (cosine_fiber_countable c).ae_notMem angleMeasure

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonAngleCosFibers
