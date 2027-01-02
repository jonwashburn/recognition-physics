import RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

namespace RecognitionPhysics.Derivation.Information.BoundaryInformation

open MeasureTheory
open scoped ENNReal
open RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

noncomputable section

variable {Ω I B E : Type*}

def constantOn (b : B) (q : Ω → B) (u : Ω → I) : Prop :=
  ∀ x y, q x = b → q y = b → u x = u y

/-- Each fiber fixes at least one of the two side readings. Which side
it fixes may depend on the boundary value. -/
def rigid (π : BlanketProjection Ω I B E) : Prop :=
  ∀ b, constantOn b π.blanket π.internal ∨ constantOn b π.blanket π.external

theorem pair_test (π : BlanketProjection Ω I B E) :
    rigid π ↔ ∀ x y, π.blanket x = π.blanket y →
      π.internal x = π.internal y ∨ π.external x = π.external y := by
  constructor
  · intro h x y hx
    exact (h (π.blanket y)).imp (fun p => p x y hx rfl) (fun p => p x y hx rfl)
  intro h b
  by_cases hc : constantOn b π.blanket π.internal
  · exact Or.inl hc
  unfold constantOn at hc
  push_neg at hc
  obtain ⟨x, y, hx, hy, hxy⟩ := hc
  have e := (h x y (hx.trans hy.symm)).resolve_left hxy
  have single (z : Ω) (hz : π.blanket z = b) : π.external z = π.external x := by
    rcases h z x (hz.trans hx.symm) with hzx | hzx
    · exact ((h z y (hz.trans hy.symm)).resolve_left
        (fun hzy => hxy (hzx.symm.trans hzy))).trans e.symm
    · exact hzx
  exact Or.inr fun a c ha hc => (single a ha).trans (single c hc).symm

variable [MeasurableSpace Ω]

theorem of_rigid (π : BlanketProjection Ω I B E) (h : rigid π)
    (P : ProbabilityMeasure Ω) : CondIndepGivenBlanket P π := by
  intro i b e
  rcases h b with hi | he
  · by_cases h : ∃ x, π.internal x = i ∧ π.blanket x = b
    · obtain ⟨x, hix, hbx⟩ := h
      have ha : atomSet π i b e = blanketExternalSet π b e := by
        ext y
        exact ⟨fun hy => hy.2, fun hy => ⟨(hi y x hy.1 hbx).trans hix, hy⟩⟩
      have hm : internalBlanketSet π i b = blanketSet π b := by
        ext y
        exact ⟨fun hy => hy.2, fun hy => ⟨(hi y x hy hbx).trans hix, hy⟩⟩
      rw [ha, hm, mul_comm]
    · have ha : atomSet π i b e = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx.1, hx.2.1⟩
      have hm : internalBlanketSet π i b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx⟩
      simp [ha, hm]
  · by_cases h : ∃ x, π.blanket x = b ∧ π.external x = e
    · obtain ⟨x, hbx, hex⟩ := h
      have ha : atomSet π i b e = internalBlanketSet π i b := by
        ext y
        exact ⟨fun hy => ⟨hy.1, hy.2.1⟩, fun hy => ⟨hy.1, hy.2, (he y x hy.2 hbx).trans hex⟩⟩
      have hm : blanketExternalSet π b e = blanketSet π b := by
        ext y
        exact ⟨fun hy => hy.1, fun hy => ⟨hy, (he y x hy hbx).trans hex⟩⟩
      rw [ha, hm]
    · have ha : atomSet π i b e = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx.2⟩
      have hm : blanketExternalSet π b e = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx⟩
      simp [ha, hm]

def pairLaw (x y : Ω) : ProbabilityMeasure Ω :=
  ⟨(1/2 : ℝ≥0∞) • Measure.dirac x + (1/2 : ℝ≥0∞) • Measure.dirac y,
    ⟨by simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.add_halves]⟩⟩

theorem obstruction [MeasurableSingletonClass Ω] (π : BlanketProjection Ω I B E)
    (x y : Ω) (hb : π.blanket x = π.blanket y) (hi : π.internal x ≠ π.internal y)
    (he : π.external x ≠ π.external y) :
    ¬ CondIndepGivenBlanket (pairLaw x y) π := by
  intro h
  specialize h (π.internal x) (π.blanket y) (π.external y)
  simp [pairLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator, atomSet, internalBlanketSet, blanketExternalSet,
    hb, hi.symm, he] at h

theorem universal_iff [MeasurableSingletonClass Ω] (π : BlanketProjection Ω I B E) :
    (∀ P : ProbabilityMeasure Ω, CondIndepGivenBlanket P π) ↔ rigid π := by
  refine ⟨?_, of_rigid π⟩
  intro h
  rw [pair_test]
  intro x y hb
  by_contra! hxy
  exact obstruction π x y hb hxy.1 hxy.2 (h _)

theorem hidden_bit :
    let full : BlanketProjection Bool Bool Bool Bool := ⟨id, id, id⟩
    let lost : BlanketProjection Bool Bool Unit Bool := ⟨id, fun _ => (), id⟩
    CondIndepGivenBlanket (pairLaw false true) full ∧
      ¬ CondIndepGivenBlanket (pairLaw false true) lost := by
  intro full lost
  refine ⟨of_rigid full (fun _ => Or.inl fun _ _ hx hy => hx.trans hy.symm) _, ?_⟩
  exact obstruction lost false true rfl (by decide) (by decide)

end

end RecognitionPhysics.Derivation.Information.BoundaryInformation
