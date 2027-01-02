import RecognitionPhysics.Derivation.ConstantsOfNature.FullTableSelection

/-! Each free coordinate below is realized by another full readout admitted
by the same data, under the explicit product completion rule. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.Derivation.Constants
open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open UnitTable UnitEquivalence ParameterContrast JointFeasibility
open NeutrinoGapRay NeutrinoWeightTotal

namespace Readings

variable {I B : Type} {E : Type*} [Fintype B] {q : Readings I B E}
  {x : ConstantsReadout}

/-- Any minimum is possible when all rows have zero total. This includes
an empty set of endpoint rows. All non-mass entries can stay fixed. -/
theorem mass_freedom (hx : q.admitted x) (hz : ∀ k, total (q.weights k) = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ y, q.admitted y ∧ y.sm = x.sm ∧ mixing y = mixing x ∧ tagged y = tagged x ∧
      spectrum y = ray q.gaps a ∧ minimum (spectrum y) = a := by
  have hs := unrestricted_minimum ⟨_, hx.2.1⟩ hz ha
  refine ⟨_, completed hx.1 hs hx.2.2.1 hx.2.2.2, rfl, mixing_assemble _ _ _ _, rfl,
    spectrum_assemble _ _ _ _, ?_⟩
  rw [spectrum_assemble, ray_minimum]

theorem distinct_mass_witness (hx : q.admitted x) (hz : ∀ k, total (q.weights k) = 0) :
    ∃ y, q.admitted y ∧ y ≠ x ∧ y.sm = x.sm ∧ mixing y = mixing x ∧
      tagged y = tagged x ∧ ∀ i, spectrum y i = spectrum x i + 1 := by
  obtain ⟨_, ha, he⟩ := (matches_iff _ _).mp hx.2.1.1
  obtain ⟨y, hy, hp, hm, ht, hr, hmin⟩ := mass_freedom hx hz (add_nonneg ha zero_le_one)
  refine ⟨y, hy, ?_, hp, hm, ht, fun i => ?_⟩
  · intro e
    rw [e] at hmin
    linarith
  · rw [hr]
    have hxi := congrFun he i
    unfold ray shift at hxi ⊢
    linarith

/-- A missing active phase can take any real value at a fixed 19 + 7 table.
This requires that the Majorana branch is allowed. -/
theorem phase_freedom (hx : q.admitted x) (hn : q.allows .majorana)
    {i : MajoranaPhase} (hi : q.phases i = none) (a : ℝ) :
    ∃ y, q.admitted y ∧ y.sm = x.sm ∧ y.neutrino = x.neutrino ∧
      ∃ h : y.nature = .majorana, y.majoranaPhases h i = a := by
  let t := fillPhases .majorana q.phases (fun _ => a)
  refine ⟨assemble x.sm (spectrum x) (mixing x) t,
    completed hx.1 hx.2.1 hx.2.2.1 (phase_witness hn _ _), rfl, ?_, rfl,
    phase_missing hi (fun _ => a)⟩
  funext j
  cases j <;> rfl

/-- Even with a given SM fit, given mixing entries and allowed type, a
consistent gap table without endpoint rows has two distinct completions. -/
theorem gaps_alone (q : Readings I B Empty) {p : SMTable} {m : Mixing}
    {n : NeutrinoNature} (hp : Fits q.D q.A q.reference q.observed p)
    (hm : q.mix m) (hn : q.allows n) (hd : Consistent q.gaps) :
    (∃ x y, q.admitted x ∧ q.admitted y ∧ y ≠ x ∧ x.sm = p ∧ y.sm = p ∧
      mixing x = m ∧ mixing y = m ∧ tagged y = tagged x ∧ x.nature = n ∧
      ∀ i, spectrum y i = spectrum x i + 1) ∧
      ¬ FullConstantsSelection q.admitted id := by
  have hs : spectralFits q.gaps q.weights q.endpoints (ray q.gaps 0) :=
    ⟨matches_ray hd le_rfl, fun k => nomatch k⟩
  let x := assemble p (ray q.gaps 0) m (fillPhases n q.phases 0)
  have hx : q.admitted x := completed hp hs hm (phase_witness hn q.phases 0)
  obtain ⟨y, hy, he, hsm, hmix, htag, hc⟩ :=
    distinct_mass_witness hx (fun k => nomatch k)
  have hxmix : mixing x = m := mixing_assemble _ _ _ _
  exact ⟨⟨x, y, hx, hy, he, rfl, hsm, hxmix, hmix.trans hxmix, htag, rfl, hc⟩,
    failure_of_realizations hy hx he⟩

variable [Fintype I]

/-- The ambiguity theorem gives arbitrary movement in the selected coordinate.
Other SM entries may have to move. The entire neutrino block stays fixed. -/
theorem sm_freedom (hx : q.admitted x) {j : SMParameter}
    (hj : ¬ ∃ z, Extracts q.D q.A j z) (a : ℝ) :
    ∃ y, q.admitted y ∧ y.sm j = a ∧ y.neutrino = x.neutrino ∧ tagged y = tagged x := by
  obtain ⟨p, hp, he⟩ := ParameterIdentifiability.ambiguity q.reference hj x.sm a
  have hf : Fits q.D q.A q.reference q.observed p := same_orbit he hx.1
  refine ⟨_, completed hf hx.2.1 hx.2.2.1 hx.2.2.2, hp, ?_, rfl⟩
  funext i
  cases i <;> rfl

omit [Fintype B] in
/-- Equal response columns are a direct obstruction even if the units are known. -/
theorem equal_columns (q : Readings I B E) {j k : SMParameter}
    (hne : j ≠ k) (h : ∀ i, q.A i j = q.A i k) :
    ¬ ∃ z, Extracts q.D q.A j z := by
  rintro ⟨z, _, hj, hk⟩
  apply hj
  have he : charge q.A z j = charge q.A z k := by
    simp only [charge, h]
  exact he.trans (hk k hne.symm)

/-- The three freedoms coexist in a single admitted readout. -/
theorem simultaneous_freedom (hx : q.admitted x) {j : SMParameter}
    (hj : ¬ ∃ z, Extracts q.D q.A j z) (hz : ∀ k, total (q.weights k) = 0)
    (hn : q.allows .majorana) {i : MajoranaPhase} (hi : q.phases i = none)
    (a b c : ℝ) (hb : 0 ≤ b) :
    ∃ y, q.admitted y ∧ y.sm j = a ∧ minimum (spectrum y) = b ∧
      mixing y = mixing x ∧ ∃ h : y.nature = .majorana, y.majoranaPhases h i = c := by
  obtain ⟨p, hp, he⟩ := ParameterIdentifiability.ambiguity q.reference hj x.sm a
  have hf : Fits q.D q.A q.reference q.observed p := same_orbit he hx.1
  have hs := unrestricted_minimum ⟨_, hx.2.1⟩ hz hb
  refine ⟨_, completed hf hs hx.2.2.1 (phase_witness hn q.phases (fun _ => c)),
    hp, ?_, mixing_assemble _ _ _ _, rfl, phase_missing hi (fun _ => c)⟩
  rw [spectrum_assemble, ray_minimum]

end Readings

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
