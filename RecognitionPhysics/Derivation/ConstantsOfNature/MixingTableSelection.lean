import RecognitionPhysics.Derivation.ConstantsOfNature.MixingDataTests
import RecognitionPhysics.Derivation.ConstantsOfNature.FullTableSelection

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables
open scoped Real ComplexConjugate
noncomputable section

open RecognitionPhysics.Derivation.Constants
open UnitTable UnitEquivalence ParameterContrast JointFeasibility
open NeutrinoGapRay NeutrinoWeightTotal

variable {I B : Type} {E : Type*} [Fintype I] [Fintype B]

/-- Interpret the free mixing constraint as exactly the chart and five readings.
All remaining blocks have their original product semantics. -/
theorem table_possible (q : Readings I B E) (r : Reading)
    (hm : ∀ m, q.mix m ↔ Matches r m) :
    (∃ x, q.admitted x) ↔
      (∀ z, Balanced q.D z → Balanced q.A z →
        monomial z q.reference = monomial z q.observed) ∧
      (NeutrinoGapRay.Consistent q.gaps ∧ ∃ a, fitsMinimum q.gaps q.weights q.endpoints a) ∧
      Feasible r ∧ ∃ n, q.allows n := by
  have e : q.mix = Matches r := funext fun m => propext (hm m)
  rw [q.possible, e, feasible_iff]

/-- Full selection replaces the existential mixing test by an algebraic one. -/
theorem table_selection (q : Readings I B E) (r : Reading)
    (hm : ∀ m, q.mix m ↔ Matches r m) :
    FullConstantsSelection q.admitted id ↔
      ((∀ z, Balanced q.D z → Balanced q.A z →
        monomial z q.reference = monomial z q.observed) ∧
       ∀ j, ∃ z, Extracts q.D q.A j z) ∧
      (NeutrinoGapRay.Consistent q.gaps ∧ ∃ k, total (q.weights k) ≠ 0 ∧
        fitsMinimum q.gaps q.weights q.endpoints
          (inferred q.gaps (q.weights k) (q.endpoints k))) ∧
      Identifying r ∧ (∃! n, q.allows n) ∧
      (q.allows .majorana → ∀ i, ∃ a, q.phases i = some a) := by
  have e : q.mix = Matches r := funext fun m => propext (hm m)
  rw [q.selection_iff, Readings.uniqueNeutrinoData, e, identifying_iff]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
