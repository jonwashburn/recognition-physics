import RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

/-! Selection across an arbitrary admitted family and within observation fibers. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

variable {W : Type*} {D : Type*}

/-- Realization is necessary even when every pair agrees. -/
theorem full_selection_iff_agreement (P : W → Prop) (r : W → ConstantsReadout) :
    FullConstantsSelection P r ↔
      (∃ w, P w) ∧ ∀ x y, P x → P y → r x = r y := by
  constructor
  · rintro ⟨hr, v, hv⟩
    exact ⟨hr, fun x y hx hy => (hv x hx).trans (hv y hy).symm⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨⟨x, hx⟩, r x, fun y hy => h y x hy hx⟩

/-- The 19 single entries, seven neutrino entries, nature, and the two
applicable phases may be compared separately on the same admitted worlds. -/
theorem selection_by_entries (P : W → Prop) (r : W → ConstantsReadout) :
    FullConstantsSelection P r ↔
      (∃ w, P w) ∧
      (∀ i x y, P x → P y → (r x).sm i = (r y).sm i) ∧
      (∀ i x y, P x → P y → (r x).neutrino i = (r y).neutrino i) ∧
      (∀ x y, P x → P y → (r x).nature = (r y).nature) ∧
      (∀ i x y, P x → P y →
        ∀ (hx : (r x).nature = .majorana) (hy : (r y).nature = .majorana),
          (r x).majoranaPhases hx i = (r y).majoranaPhases hy i) := by
  rw [full_selection_iff_agreement]
  constructor
  · rintro ⟨hr, h⟩
    have hc := fun x y hx hy => (readout_eq_iff _ _).mp (h x y hx hy)
    exact ⟨hr, fun i x y hx hy => (hc x y hx hy).1 i,
      fun i x y hx hy => (hc x y hx hy).2.1 i,
      fun x y hx hy => (hc x y hx hy).2.2.1,
      fun i x y hx hy a b => (hc x y hx hy).2.2.2 a b i⟩
  · rintro ⟨hr, hs, hn, ht, hp⟩
    exact ⟨hr, fun x y hx hy => (readout_eq_iff _ _).mpr
      ⟨fun i => hs i x y hx hy, fun i => hn i x y hx hy, ht x y hx hy,
        fun a b i => hp i x y hx hy a b⟩⟩

/-- Agreement is tested only within each realized observation fiber. -/
theorem selection_on_fibers_iff (P : W → Prop) (r : W → ConstantsReadout)
    (observe : W → D) :
    (∀ d, (∃ w, P w ∧ observe w = d) →
      FullConstantsSelection (fun w => P w ∧ observe w = d) r) ↔
      (∀ x y, P x → P y → observe x = observe y → r x = r y) := by
  constructor
  · intro h x y hx hy he
    have hf := h (observe y) ⟨y, hy, rfl⟩
    exact ((full_selection_iff_agreement _ _).mp hf).2 x y ⟨hx, he⟩ ⟨hy, rfl⟩
  · intro h d hd
    exact (full_selection_iff_agreement _ _).mpr
      ⟨hd, fun x y hx hy => h x y hx.1 hy.1 (hx.2.trans hy.2.symm)⟩

/-- Restricted physical families can inherit uniqueness from a larger completion
space only if the restricted family has a realization. -/
theorem selection_of_inclusion {P : W → Prop} {r : W → ConstantsReadout}
    {Q : ConstantsReadout → Prop} (hr : ∃ w, P w)
    (hsub : ∀ w, P w → Q (r w)) (hu : FullConstantsSelection Q id) :
    FullConstantsSelection P r := by
  obtain ⟨_, v, hv⟩ := hu
  exact ⟨hr, v, fun w hw => hv _ (hsub w hw)⟩

/-- Failure of uniqueness transfers in the other direction only with witnesses
in the actual admitted family. -/
theorem failure_of_realizations {P : W → Prop} {r : W → ConstantsReadout}
    {x y : W} (hx : P x) (hy : P y) (h : r x ≠ r y) :
    ¬ FullConstantsSelection P r :=
  fun hs => h (((full_selection_iff_agreement _ _).mp hs).2 x y hx hy)

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
