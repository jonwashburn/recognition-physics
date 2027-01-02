import RecognitionPhysics.Derivation.Foundation.OrderSensitiveBracket
import RecognitionPhysics.Derivation.Foundation.PointingFrameOrientation
import RecognitionPhysics.Derivation.Foundation.DimensionForcing
import RecognitionPhysics.Foundation.LinkedCircles

namespace RecognitionPhysics.Derivation.Foundation.SpatialLinks

open Matrix SpatialRotationBracket SpatialCrossProductWitness SpatialOrientationMemory DimensionForcing RecognitionPhysics.Foundation.LinkedCircles
open scoped Matrix
noncomputable section

/-- Each condition concerns the same natural-number dimension D. -/
theorem spatial_signatures (D : ℕ) :
    ((∃ B : DirectionBracket D, Turns B ∧ Sensitive B) ↔ D = 3) ∧
    ((∃ B : DirectionBracket D, Proper B ∧ (∀ u, B u u = 0) ∧ Signal B) ↔ D = 3) ∧
    (Nonempty (PointingMemory D) ↔ D = 3) ∧
    (HasLinkedPair D ↔ D = 3) ∧
    (SupportsNontrivialLinking D ↔ D = 3) ∧
    (EightTickFromDimension D = eight_tick ↔ D = 3) := by
  refine ⟨sensitive_turns_exist D, ?_, ?_, pair_iff_three D,
    (pair_iff_detector D).symm.trans (pair_iff_three D), ?_⟩
  · constructor
    · rintro ⟨B,p,b,h⟩
      exact sensitive_dimension (proper_turns p) (alternating_sensitive b h)
    · rintro rfl
      exact ⟨directionBracket, cross_proper, directionBracket_alternating,
        directionBracket_nonzero⟩
  · exact ⟨fun ⟨P⟩ => dimension_three P, by rintro rfl; exact ⟨standardThree⟩⟩
  · exact ⟨eight_tick_forces_D3 D, by rintro rfl; rfl⟩

/-- For a specified proper-equivariant response with signal, order sensitivity
is equivalent to each existence signature. No direction of this equivalence
assigns physical meaning to a mathematical witness. -/
theorem response_links {D : ℕ} {B : DirectionBracket D} (p : Proper B) (h : Signal B) :
    (Sensitive B ↔ Nonempty (PointingMemory D)) ∧
    (Sensitive B ↔ HasLinkedPair D) ∧
    (Sensitive B ↔ SupportsNontrivialLinking D) ∧
    (Sensitive B ↔ EightTickFromDimension D = eight_tick) := by
  obtain ⟨_,_,m,c,l,e⟩ := spatial_signatures D
  have s := sensitive_iff_three p h
  exact ⟨s.trans m.symm, s.trans c.symm, s.trans l.symm, s.trans e.symm⟩

theorem one_axis_exception :
    Proper productOne ∧ Signal productOne ∧ ¬ Sensitive productOne ∧
    ¬ Nonempty (PointingMemory 1) ∧ ¬ HasLinkedPair 1 ∧
    EightTickFromDimension 1 ≠ eight_tick := by
  have p := proper_one productOne
  have s : Signal productOne := ⟨1,1,product_one_signal⟩
  have n : ¬ Sensitive productOne := fun ⟨u,v,h⟩ => h (one_symmetric _ u v)
  obtain ⟨m,c,_,e⟩ := response_links p s
  exact ⟨p,s,n,mt m.mpr n,mt c.mpr n,mt e.mpr n⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialLinks
