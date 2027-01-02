import RecognitionPhysics.Derivation.Constants.UnitEquivalence

namespace RecognitionPhysics.Derivation.Constants.ParameterContrast

noncomputable section

open IntegralUnitTests UnitTable UnitEquivalence

variable {I B P : Type}

/-- A supplied positive baseline and integer response matrix in log coordinates. -/
def model [Fintype P] (r : Positive I) (A : I → P → ℤ) (p : P → ℝ) : Positive I :=
  positiveExp (fun i => logs r i + linear A p i)

theorem model_value [Fintype P] (r : Positive I) (A : I → P → ℤ) (p : P → ℝ) (i : I) :
    (model r A p i).val = (r i).val * monomial (A i) (positiveExp p) := by
  rw [← log_eq (model r A p i).property (mul_pos (r i).property (monomial_pos _ _)),
    Real.log_mul (r i).property.ne.symm (monomial_pos _ _).ne.symm, log_monomial, logs_exp]
  change logs (model r A p) i = _
  rw [model, logs_exp]
  rfl

theorem model_equivalent [Fintype B] [Fintype P] (r : Positive I)
    (D : I → B → ℤ) (A : I → P → ℤ) (p q : P → ℝ) :
    Equivalent D (model r A p) (model r A q) ↔
      ∃ t, ∀ i, linear A q i - linear A p i = linear D t i := by
  rw [equivalent_iff_linear]
  simp only [model, logs_exp, add_sub_add_left_eq_sub, funext_iff]

variable [Fintype I]

/-- An integer product cancels the units and every parameter except the target. -/
def Extracts (D : I → B → ℤ) (A : I → P → ℤ) (j : P) (z : I → ℤ) : Prop :=
  Balanced D z ∧ charge A z j ≠ 0 ∧ ∀ k, k ≠ j → charge A z k = 0

theorem contrast [Fintype P] (r : Positive I) (A : I → P → ℤ) (p : P → ℝ) (z : I → ℤ) :
    Real.log (monomial z (model r A p)) - Real.log (monomial z r) =
      ∑ k, (charge A z k : ℝ) * p k := by
  rw [log_monomial, log_monomial, model, logs_exp, ← test_linear]
  simp only [test, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]

theorem recover [Fintype P] [Fintype B] {D : I → B → ℤ} {A : I → P → ℤ}
    {j : P} {z : I → ℤ} (hz : Extracts D A j z) {r y : Positive I} {p : P → ℝ}
    (hy : Equivalent D (model r A p) y) :
    p j = (Real.log (monomial z y) - Real.log (monomial z r)) / charge A z j := by
  have hn : (charge A z j : ℝ) ≠ 0 := by exact_mod_cast hz.2.1
  rw [← (equivalent_iff_all D _ _).1 hy z hz.1, contrast, eq_div_iff hn,
    Finset.sum_eq_single j]
  · exact mul_comm _ _
  · exact fun k _ hk => by simp [hz.2.2 k hk]
  · simp

/-- Add the other parameter columns to the nuisance dimensions. -/
def nuisance [DecidableEq P] (D : I → B → ℤ) (A : I → P → ℤ) (j : P) (i : I) :
    B ⊕ P → ℤ := Sum.elim (D i) (fun k => if k = j then 0 else A i k)

theorem nuisance_balance [DecidableEq P] (D : I → B → ℤ) (A : I → P → ℤ)
    (j : P) (z : I → ℤ) :
    Balanced (nuisance D A j) z ↔ Balanced D z ∧ ∀ k, k ≠ j → charge A z k = 0 := by
  constructor
  · intro h
    refine ⟨fun b => h (.inl b), fun k hk => ?_⟩
    simpa [charge, nuisance, hk] using h (.inr k)
  · rintro ⟨hD, hA⟩ (b | k)
    · exact hD b
    · by_cases hk : k = j
      · simp [charge, nuisance, hk]
      · simpa [charge, nuisance, hk] using hA k hk

/-- Absence of an extracting product is exactly a real linear dependence. -/
theorem no_extractor_iff [Fintype P] [Fintype B] [DecidableEq P] (D : I → B → ℤ)
    (A : I → P → ℤ) (j : P) :
    (¬ ∃ z, Extracts D A j z) ↔
      ∃ t, (fun i => (A i j : ℝ)) = linear (nuisance D A j) t := by
  rw [image_iff]
  have hcast (z : I → ℤ) :
      test z (fun i => (A i j : ℝ)) = 0 ↔ charge A z j = 0 := by
    rw [← Int.cast_eq_zero (α := ℝ)]
    simp [charge, test]
  simp only [nuisance_balance, hcast, Extracts]
  grind

end

end RecognitionPhysics.Derivation.Constants.ParameterContrast
