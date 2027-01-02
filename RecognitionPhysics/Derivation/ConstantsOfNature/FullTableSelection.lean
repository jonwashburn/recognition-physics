import RecognitionPhysics.Derivation.ConstantsOfNature.JointEndpointRows
import RecognitionPhysics.Derivation.ConstantsOfNature.ConditionalPhaseData
import RecognitionPhysics.Derivation.Constants.PhysicalTableSelection
import RecognitionPhysics.Derivation.Constants.FiniteParameterTests

/-! Full-table completion in the product of the public log-linear response
model, squared-mass gaps and endpoint rows, an arbitrary mixing constraint
and allowed tags with partially specified phases. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.Derivation.Constants
open UnitTable UnitEquivalence ParameterContrast JointFeasibility
open NeutrinoGapRay NeutrinoWeightTotal

structure Readings (I B : Type) (E : Type*) where
  D : I → B → ℤ
  A : I → SMParameter → ℤ
  reference : Positive I
  observed : Positive I
  gaps : Gaps
  weights : E → Weights
  endpoints : E → ℝ
  mix : Mixing → Prop
  allows : NeutrinoNature → Prop
  phases : PhaseData

variable {I B : Type} {E : Type*}

namespace Readings

/-- Every simultaneous fit is admitted, with independent choices between blocks. -/
def admitted [Fintype B] (q : Readings I B E) : ConstantsReadout → Prop :=
  completions (Fits q.D q.A q.reference q.observed)
    (spectralFits q.gaps q.weights q.endpoints) q.mix (phaseFits q.allows q.phases)

def uniqueNeutrinoData (q : Readings I B E) : Prop :=
  (Consistent q.gaps ∧ ∃ k, total (q.weights k) ≠ 0 ∧
    fitsMinimum q.gaps q.weights q.endpoints
      (inferred q.gaps (q.weights k) (q.endpoints k))) ∧
  (∃! m, q.mix m) ∧ (∃! n, q.allows n) ∧
  (q.allows .majorana → ∀ i, ∃ a, q.phases i = some a)

theorem selection_split [Fintype B] (q : Readings I B E) :
    FullConstantsSelection q.admitted id ↔
      (∃! p, Fits q.D q.A q.reference q.observed p) ∧ q.uniqueNeutrinoData := by
  rw [admitted, selection_by_blocks, spectral_unique_iff, phase_unique_iff]
  rfl

variable [Fintype I] [Fintype B]

theorem possible (q : Readings I B E) :
    (∃ x, q.admitted x) ↔
      (∀ z, Balanced q.D z → Balanced q.A z →
        monomial z q.reference = monomial z q.observed) ∧
      (Consistent q.gaps ∧ ∃ a, fitsMinimum q.gaps q.weights q.endpoints a) ∧
      (∃ m, q.mix m) ∧ ∃ n, q.allows n := by
  rw [admitted, completion_exists, possible_iff_products, spectral_possible, phase_possible]

theorem selection_iff (q : Readings I B E) :
    FullConstantsSelection q.admitted id ↔
      ((∀ z, Balanced q.D z → Balanced q.A z →
        monomial z q.reference = monomial z q.observed) ∧
       ∀ j, ∃ z, Extracts q.D q.A j z) ∧ q.uniqueNeutrinoData := by
  rw [selection_split, unique_fit_iff]

/-- Finite products for the Standard Model block can be chosen before the readings.
The mixing and tag predicates remain supplied, with no decidability assumption. -/
theorem finite_products (D : I → B → ℤ) (A : I → SMParameter → ℤ) :
    ∃ (Z : I → I → ℤ) (W : SMParameter → I → I → ℤ),
      (∀ i, Balanced D (Z i) ∧ Balanced A (Z i)) ∧
      (∀ j i, Balanced D (W j i) ∧ ∀ k, k ≠ j → charge A (W j i) k = 0) ∧
      ∀ q : Readings I B E, q.D = D → q.A = A →
        (FullConstantsSelection q.admitted id ↔
          ((∀ i, monomial (Z i) q.reference = monomial (Z i) q.observed) ∧
           ∀ j, ∃ i, charge A (W j i) j ≠ 0) ∧ q.uniqueNeutrinoData) := by
  obtain ⟨Z, W, hz, hw, he⟩ := FiniteParameterTests.finite_fit_criterion D A
  refine ⟨Z, W, hz, hw, ?_⟩
  intro q hd ha
  rw [selection_split, hd, ha, (he q.reference q.observed).2]

end Readings

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
