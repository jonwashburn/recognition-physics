import RecognitionPhysics.Derivation.Constants.ParameterContrast

namespace RecognitionPhysics.Derivation.Constants.ParameterIdentifiability

noncomputable section

open UnitTable UnitEquivalence ParameterContrast

variable {I B P : Type}

theorem linear_shift {S : Type} [Fintype S] (A : I → S → ℤ)
    (p v : S → ℝ) (a : ℝ) (i : I) :
    linear A (fun k => p k + a * v k) i = linear A p i + a * linear A v i := by
  simp only [linear, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

variable [Fintype B] [Fintype P]

theorem nuisance_linear [DecidableEq P] (D : I → B → ℤ) (A : I → P → ℤ)
    (j : P) (t : B ⊕ P → ℝ) (i : I) :
    linear (nuisance D A j) t i =
      linear D (fun b => t (.inl b)) i +
      linear A (fun k => if k = j then 0 else t (.inr k)) i := by
  simp only [linear, nuisance, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = j <;> simp [hk]

def Identifies (r : Positive I) (D : I → B → ℤ) (A : I → P → ℤ) (j : P) : Prop :=
  ∀ p q, Equivalent D (model r A p) (model r A q) → p j = q j

variable [Fintype I]

/-- If the target cannot be isolated it can move by any amount, at every input.
    The other parameters and the base units may have to move together. -/
theorem ambiguity (r : Positive I) {D : I → B → ℤ} {A : I → P → ℤ} {j : P}
    (h : ¬ ∃ z, Extracts D A j z) (p : P → ℝ) (a : ℝ) :
    ∃ q, q j = a ∧ Equivalent D (model r A p) (model r A q) := by
  classical
  obtain ⟨t, ht⟩ := (no_extractor_iff D A j).1 h
  let w (k : P) := if k = j then 0 else t (.inr k)
  let v (k : P) : ℝ := (if j = k then 1 else 0) - w k
  let u (b : B) := t (.inl b)
  have he (i : I) : linear A v i = linear D u i := by
    have eq : (A i j : ℝ) = linear D u i + linear A w i :=
      (congrFun ht i).trans (nuisance_linear D A j t i)
    have hh : linear A v i = (A i j : ℝ) - linear A w i := by
      simp [linear, v, mul_sub, Finset.sum_sub_distrib, mul_ite]
    rw [hh, eq]
    ring
  refine ⟨fun k => p k + (a - p j) * v k, by simp [v, w], ?_⟩
  rw [model_equivalent]
  refine ⟨fun b => 0 + (a - p j) * u b, fun i => ?_⟩
  rw [linear_shift, linear_shift, he]
  simp [linear]

theorem identifies_iff (r : Positive I) (D : I → B → ℤ) (A : I → P → ℤ) (j : P) :
    Identifies r D A j ↔ ∃ z, Extracts D A j z := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q, hq, he⟩ := ambiguity r hn (fun _ => 0) 1
    exact zero_ne_one ((h _ _ he).trans hq)
  · rintro ⟨z, hz⟩ p q he
    have hq : Equivalent D (model r A q) (model r A q) :=
      (equivalent_iff_all _ _ _).2 fun _ _ => rfl
    exact (recover hz he).trans (recover hz hq).symm

/-- Joint identification has an integer certificate for each real coordinate. -/
theorem jointly_iff (r : Positive I) (D : I → B → ℤ) (A : I → P → ℤ) :
    (∀ p q, Equivalent D (model r A p) (model r A q) → p = q) ↔
      ∀ j, ∃ z, Extracts D A j z := by
  simp only [← identifies_iff r D A, Identifies]
  exact ⟨fun h j p q he => congrFun (h p q he) j, fun h p q he => funext fun j => h j p q he⟩

end

end RecognitionPhysics.Derivation.Constants.ParameterIdentifiability
