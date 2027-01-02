import RecognitionPhysics.Derivation.ConstantsOfNature.ParameterTarget

/-! A table with two unconditional phase slots has a redundancy in the Dirac branch.
The public dependent type removes exactly those slots. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

/-- Equality tests for the full public readout. Both phase proofs are explicit. -/
theorem readout_eq_iff (x y : ConstantsReadout) :
    x = y ↔ (∀ i, x.sm i = y.sm i) ∧
      (∀ i, x.neutrino i = y.neutrino i) ∧ x.nature = y.nature ∧
      ∀ (hx : x.nature = .majorana) (hy : y.nature = .majorana) (i : MajoranaPhase),
        x.majoranaPhases hx i = y.majoranaPhases hy i := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ _ _ => rfl⟩
  · cases x with
    | mk s n t p =>
      cases y with
      | mk a b u q =>
        rintro ⟨hs, hn, ht, hp⟩
        have hsa : s = a := funext hs
        have hnb : n = b := funext hn
        change t = u at ht
        subst a b u
        have hpq : p = q := funext fun h => funext (hp h h)
        rw [hpq]

/-- An unmasked table can contain two extra entries even for a Dirac state. -/
structure RawTable where
  sm : SMTable
  neutrino : NeutrinoTable
  nature : NeutrinoNature
  phases : MajoranaPhase → ℝ

def decode (x : RawTable) : ConstantsReadout :=
  ⟨x.sm, x.neutrino, x.nature, fun _ => x.phases⟩

def representative (x : ConstantsReadout) : RawTable :=
  ⟨x.sm, x.neutrino, x.nature,
    if h : x.nature = .majorana then x.majoranaPhases h else fun _ => 0⟩

theorem decode_representative (x : ConstantsReadout) : decode (representative x) = x := by
  refine (readout_eq_iff _ _).mpr ⟨fun _ => rfl, fun _ => rfl, rfl, ?_⟩
  intro _ h i
  simp [decode, representative, h]

theorem decode_eq_iff (x y : RawTable) :
    decode x = decode y ↔ x.sm = y.sm ∧ x.neutrino = y.neutrino ∧
      x.nature = y.nature ∧ (x.nature = .majorana → x.phases = y.phases) := by
  rw [readout_eq_iff]
  constructor
  · rintro ⟨hs, hn, ht, hp⟩
    exact ⟨funext hs, funext hn, ht, fun h => funext (hp h (ht.symm.trans h))⟩
  · rintro ⟨hs, hn, ht, hp⟩
    exact ⟨congrFun hs, congrFun hn, ht, fun h _ => congrFun (hp h)⟩

/-- The quotient identifies Dirac rows differing only in their two inactive slots. -/
def rawQuotient : Quotient (Setoid.ker decode) ≃ ConstantsReadout where
  toFun := Quotient.lift decode (fun _ _ h => h)
  invFun x := Quotient.mk _ (representative x)
  left_inv := by
    intro x
    refine Quotient.inductionOn x fun y => ?_
    exact Quotient.sound (s := Setoid.ker decode)
      (a := representative (decode y)) (b := y) (decode_representative (decode y))
  right_inv := decode_representative

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
