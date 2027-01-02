import RecognitionPhysics.Derivation.Constants.ParameterIdentifiability

namespace RecognitionPhysics.Derivation.Constants.JointFeasibility

noncomputable section

open UnitTable UnitEquivalence ParameterContrast ParameterIdentifiability

variable {I B P : Type}

/-- Treat changes in units and parameters as a single larger family of columns. -/
def joint (D : I → B → ℤ) (A : I → P → ℤ) (i : I) : B ⊕ P → ℤ :=
  Sum.elim (D i) (A i)

theorem joint_balance [Fintype I] (D : I → B → ℤ) (A : I → P → ℤ) (z : I → ℤ) :
    Balanced (joint D A) z ↔ Balanced D z ∧ Balanced A z := by
  constructor
  · exact fun h => ⟨fun b => h (.inl b), fun k => h (.inr k)⟩
  · rintro ⟨hb, hp⟩ (b | k)
    · exact hb b
    · exact hp k

variable [Fintype B] [Fintype P]

theorem joint_linear (D : I → B → ℤ) (A : I → P → ℤ) (t : B ⊕ P → ℝ) (i : I) :
    linear (joint D A) t i = linear D (fun b => t (.inl b)) i +
      linear A (fun k => t (.inr k)) i := by
  simp only [linear, joint, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

def Fits (D : I → B → ℤ) (A : I → P → ℤ) (r y : Positive I) (p : P → ℝ) : Prop :=
  Equivalent D (model r A p) y

theorem possible_iff (D : I → B → ℤ) (A : I → P → ℤ) (r y : Positive I) :
    (∃ p, Fits D A r y p) ↔ Equivalent (joint D A) r y := by
  simp only [Fits, equivalent_iff_linear, model, logs_exp, funext_iff, joint_linear]
  constructor
  · rintro ⟨p, u, h⟩
    refine ⟨Sum.elim u p, fun i => ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [h i]
  · rintro ⟨t, h⟩
    refine ⟨fun k => t (.inr k), fun b => t (.inl b), fun i => ?_⟩
    linarith [h i]

variable [Fintype I]

theorem possible_iff_products (D : I → B → ℤ) (A : I → P → ℤ) (r y : Positive I) :
    (∃ p, Fits D A r y p) ↔
      ∀ z, Balanced D z → Balanced A z → monomial z r = monomial z y := by
  simp only [possible_iff, equivalent_iff_all, joint_balance, and_imp]

theorem same_orbit {D : I → B → ℤ} {x y v : Positive I}
    (h : Equivalent D x y) (g : Equivalent D x v) : Equivalent D y v :=
  (equivalent_iff_all _ _ _).2 fun z hz =>
    ((equivalent_iff_all _ _ _).1 h z hz).symm.trans ((equivalent_iff_all _ _ _).1 g z hz)

theorem fits_unique_iff {D : I → B → ℤ} {A : I → P → ℤ} {r y : Positive I} {p : P → ℝ}
    (hp : Fits D A r y p) (j : P) :
    (∀ q, Fits D A r y q → q j = p j) ↔ ∃ z, Extracts D A j z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q, hq, he⟩ := ambiguity r hn p (p j + 1)
    have hne := h q (same_orbit he hp)
    linarith
  · rintro ⟨z, hz⟩ q hq
    exact (recover hz hq).trans (recover hz hp).symm

/-- An exact existence and uniqueness test. Only the first conjunct uses the data. -/
theorem unique_fit_iff (D : I → B → ℤ) (A : I → P → ℤ) (r y : Positive I) :
    (∃! p, Fits D A r y p) ↔
      (∀ z, Balanced D z → Balanced A z → monomial z r = monomial z y) ∧
      ∀ j, ∃ z, Extracts D A j z := by
  rw [← possible_iff_products]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, hp⟩, fun j => (fits_unique_iff hp j).1 fun q hq => congrFun (h q hq) j⟩
  · rintro ⟨⟨p, hp⟩, h⟩
    exact ⟨p, hp, fun q hq => funext (fun j => (fits_unique_iff hp j).2 (h j) q hq)⟩

end

end RecognitionPhysics.Derivation.Constants.JointFeasibility
