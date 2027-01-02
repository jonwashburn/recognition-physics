import RecognitionPhysics.Derivation.ConstantsOfNature.FullTableComparison

/-! Necessity for the complete comparison class, even with the mixing
entries and the active phase block fixed. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.Derivation.Constants
open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open UnitTable UnitEquivalence ParameterContrast ParameterIdentifiability JointFeasibility
open NeutrinoGapRay NeutrinoWeightTotal

variable {I B : Type} [Fintype I] [Fintype B]

/-- With any fixed consistent gap table, mixing values and tagged phases,
test every real SM table and every nonnegative spectrum allowed by those gaps.
Both separation conditions are necessary on this class. -/
theorem uniform_recovery_iff (D : I → B → ℤ) (A : I → SMParameter → ℤ)
    (r : Positive I) (w : Weights) (d : Gaps) (hd : Consistent d)
    (m : Mixing) (t : TaggedPhases) :
    (∀ (x y : ConstantsReadout) (u v : Positive I),
      mixing x = m → mixing y = m → tagged x = t → tagged y = t →
      Matches d (spectrum x) → Matches d (spectrum y) →
      Fits D A r u x.sm → Fits D A r v y.sm →
      agree D w u v x y → x = y) ↔
      (∀ j, ∃ z, Extracts D A j z) ∧ total w ≠ 0 := by
  have self (p : SMTable) : Fits D A r (model r A p) p :=
    (equivalent_iff_all D _ _).mpr (fun _ _ => rfl)
  have hm (p : SMTable) (a : ℝ) (ha : 0 ≤ a) :
      Matches d (spectrum (assemble p (ray d a) m t)) := by
    rw [spectrum_assemble]
    exact matches_ray hd ha
  constructor
  · intro h
    constructor
    · apply (jointly_iff r D A).mp
      intro p q he
      have e := h (assemble p (ray d 0) m t) (assemble q (ray d 0) m t)
        _ _ (mixing_assemble _ _ _ _) (mixing_assemble _ _ _ _) rfl rfl
        (hm p 0 le_rfl) (hm q 0 le_rfl) (self p) (self q)
        ⟨he, by rw [spectrum_assemble, spectrum_assemble],
          (mixing_assemble _ _ _ _).trans (mixing_assemble _ _ _ _).symm, rfl⟩
      exact congrArg ConstantsReadout.sm e
    · intro hz
      have e := h (assemble 0 (ray d 0) m t) (assemble 0 (ray d 1) m t)
        _ _ (mixing_assemble _ _ _ _) (mixing_assemble _ _ _ _) rfl rfl
        (hm 0 0 le_rfl) (hm 0 1 zero_le_one) (self 0) (self 0)
        ⟨self 0, by
          rw [spectrum_assemble, spectrum_assemble]
          simp only [massData, zero_total_blind hz,
            show ∀ a i j, gap (ray d a) i j = d i j from
              fun a i j => (gap_shift _ a i j).trans (shape_gap hd i j)],
          rfl, rfl⟩
      have hs := congrArg spectrum e
      rw [spectrum_assemble, spectrum_assemble] at hs
      exact zero_ne_one (ray_injective d hs)
  · rintro ⟨hsep, hw⟩ x y u v _ _ _ _ _ _ hx hy
    exact (pair_iff_agree hsep hw hx hy).mpr

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
