import RecognitionPhysics.Derivation.ConstantsOfNature.MixingDataTests
import RecognitionPhysics.Derivation.ConstantsOfNature.FullTableComparison

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables
open scoped Real ComplexConjugate
noncomputable section

open RecognitionPhysics.Derivation.Constants
open UnitTable UnitEquivalence ParameterContrast JointFeasibility
open NeutrinoWeightTotal Real

/-- We choose the three squared electron entries for one endpoint row. -/
def electronWeights (r : Reading) : Weights := ![1-r.e2-r.e3,r.e2,r.e3]

theorem electron_total (r : Reading) : total (electronWeights r) = 1 := by
  simp [total, electronWeights, Fin.sum_univ_succ]

theorem electron_entries (x y z t : ℝ) :
    electronWeights (sample (pack x y z t)) =
      ![Complex.normSq (entries x y z t).e1, Complex.normSq (entries x y z t).e2,
        Complex.normSq (entries x y z t).e3] := by
  funext i
  fin_cases i
  · change 1 - (sample (pack x y z t)).e2 - (sample (pack x y z t)).e3 =
      Complex.normSq (entries x y z t).e1
    rw [sample_pack]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, entries, Complex.normSq_apply, cos_square]
    ring_nf
    rw [cos_square x, cos_square y]
    ring
  · rfl
  · rfl

theorem electron_nonneg {r : Reading} (f : Feasible r) (i : Fin 3) :
    0 ≤ electronWeights r i := by
  obtain ⟨m, _, e⟩ := (feasible_iff _).mpr f
  rw [← e, ← pack_slots m, electron_entries]
  fin_cases i <;> exact Complex.normSq_nonneg _

variable {I B : Type} [Fintype I] [Fintype B]

/-- The two endpoint rows are calculated separately from each reading.
The comparison does not require the models to vary independently. -/
theorem observed_pair_iff {D : I → B → ℤ} {A : I → SMParameter → ℤ}
    {r u v : Positive I} {x y : ConstantsReadout}
    (hsep : ∀ j, ∃ z, Extracts D A j z)
    (hx : Fits D A r u x.sm) (hy : Fits D A r v y.sm)
    (cx : Chart (mixing x)) (cy : Chart (mixing y)) (ix : Interior (mixing x)) :
    x = y ↔ Equivalent D u v ∧ sample (mixing x) = sample (mixing y) ∧
      massData (electronWeights (sample (mixing x))) (spectrum x) =
      massData (electronWeights (sample (mixing y))) (spectrum y) ∧
      tagged x = tagged y := by
  have hw : total (electronWeights (sample (mixing x))) ≠ 0 := by
    rw [electron_total]; exact one_ne_zero
  rw [pair_iff_agree hsep hw hx hy, agree]
  constructor
  · rintro ⟨u0,a,e,d⟩
    exact ⟨u0,congrArg sample e,by rw [← e]; exact a,d⟩
  · rintro ⟨u0,e,a,d⟩
    rw [← e] at a
    exact ⟨u0,a,interior_injective cx cy ix e,d⟩

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
