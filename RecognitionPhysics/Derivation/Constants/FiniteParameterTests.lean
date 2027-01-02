import RecognitionPhysics.Derivation.Constants.JointFeasibility

namespace RecognitionPhysics.Derivation.Constants.FiniteParameterTests

noncomputable section

open IntegralUnitTests UnitTable UnitEquivalence ParameterContrast JointFeasibility

variable {I B P : Type} [Fintype I] [Fintype B] [Fintype P]

/-- Search among at most one product per reading, for each target coordinate.
    A zero target charge leaves that test uninformative. -/
theorem finite_extractors (D : I → B → ℤ) (A : I → P → ℤ) :
    ∃ W : P → I → I → ℤ,
      (∀ j i, Balanced D (W j i) ∧ ∀ k, k ≠ j → charge A (W j i) k = 0) ∧
        ∀ j, (∃ z, Extracts D A j z) ↔ ∃ i, charge A (W j i) j ≠ 0 := by
  classical
  choose W hb he using fun j => finite_tests (nuisance D A j)
  have hs (j : P) (i : I) := (nuisance_balance D A j _).1 (hb j i)
  refine ⟨W, hs, fun j => ?_⟩
  constructor
  · intro h
    by_contra! hn
    apply (no_extractor_iff D A j).2 _ h
    apply (he j _).2
    intro i
    have hc : (charge A (W j i) j : ℝ) = 0 := by rw [hn i, Int.cast_zero]
    simpa [test, charge] using hc
  · rintro ⟨i, hi⟩
    exact ⟨W j i, (hs j i).1, hi, (hs j i).2⟩

/-- These two finite families depend only on the two integer matrices.
    The first tests whether a fit exists. The second tests uniqueness when it does. -/
theorem finite_fit_criterion (D : I → B → ℤ) (A : I → P → ℤ) :
    ∃ (Z : I → I → ℤ) (W : P → I → I → ℤ),
      (∀ i, Balanced D (Z i) ∧ Balanced A (Z i)) ∧
      (∀ j i, Balanced D (W j i) ∧ ∀ k, k ≠ j → charge A (W j i) k = 0) ∧
      ∀ r y,
        ((∃ p, Fits D A r y p) ↔ ∀ i, monomial (Z i) r = monomial (Z i) y) ∧
        ((∃! p, Fits D A r y p) ↔
          (∀ i, monomial (Z i) r = monomial (Z i) y) ∧
          ∀ j, ∃ i, charge A (W j i) j ≠ 0) := by
  obtain ⟨Z, hb, he⟩ := finite_classification (joint D A)
  obtain ⟨W, hw, hj⟩ := finite_extractors D A
  refine ⟨Z, W, fun i => (joint_balance D A _).1 (hb i), hw, fun r y => ?_⟩
  rw [unique_fit_iff, ← possible_iff_products, possible_iff, he]
  simp only [hj, iff_self, and_self]

end

end RecognitionPhysics.Derivation.Constants.FiniteParameterTests
