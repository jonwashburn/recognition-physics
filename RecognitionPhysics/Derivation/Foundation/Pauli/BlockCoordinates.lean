import RecognitionPhysics.Derivation.Foundation.Pauli.BlockSpan

/-!
# Coordinates for every representation of the four blocks

A unital complex algebra action is enough. No basis, finiteness, faithfulness,
inner product or choice of the dimensions of the four spaces is required.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates

def E (s : Fin 4) (i j : Fin 16) : ComplexBlocks := complexify (blockUnit s i j)

theorem entry (s t : Fin 4) (i j x y : Fin 16) :
    E s i j t x y = if t = s ∧ x = i ∧ y = j then 1 else 0 := by
  simp [E, complexify_apply, blockUnit]

theorem left_entry (M : ComplexBlocks) (s t : Fin 4) (i j x y : Fin 16) :
    (E s i j * M) t x y = if t = s ∧ x = i then M t j y else 0 := by
  rw [Pi.mul_apply, Matrix.mul_apply]
  simp [entry, ite_and, ite_mul, Finset.sum_ite_irrel]

theorem right_entry (M : ComplexBlocks) (s t : Fin 4) (i j x y : Fin 16) :
    (M * E s i j) t x y = if t = s ∧ y = j then M t x i else 0 := by
  rw [Pi.mul_apply, Matrix.mul_apply]
  simp [entry, ite_and, mul_ite, Finset.sum_ite_irrel]

theorem product (s t : Fin 4) (i j k l : Fin 16) :
    E s i j * E t k l = if s = t ∧ j = k then E s i l else 0 := by
  funext u
  ext x y
  rw [left_entry, entry]
  by_cases h : s = t ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hu : u = s <;> simp [entry, hu, ite_and]
  · rw [if_neg h]
    by_cases a : u = s
    · subst u
      simp [show ¬(s = t ∧ j = k ∧ y = l) from fun b => h ⟨b.1, b.2.1⟩]
    · simp [a]

theorem diagonal : ∑ s : Fin 4, ∑ i : Fin 16, E s i i = 1 := by
  funext t
  ext x y
  simp [Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply, entry, ite_and,
    Finset.sum_ite_irrel, eq_comm]

theorem row (s : Fin 4) (i : Fin 16) (M : ComplexBlocks) :
    E s 0 i * M = ∑ j : Fin 16, M s i j • E s 0 j := by
  funext t
  ext x y
  by_cases h : t = s
  · subst t
    simp [left_entry, Finset.sum_apply, Matrix.sum_apply, entry, Matrix.smul_apply,
      ite_and, mul_ite, Finset.sum_ite_irrel]
  · simp [left_entry, Finset.sum_apply, Matrix.sum_apply, entry, Matrix.smul_apply, h]

theorem corner (s : Fin 4) (i j : Fin 16) (M : ComplexBlocks) :
    E s 0 i * M * E s j 0 = M s i j • E s 0 0 := by
  funext t
  ext x y
  by_cases h : t = s
  · subst t
    simp [right_entry, left_entry, entry, Matrix.smul_apply, ite_and, mul_ite]
    split_ifs <;> rfl
  · simp [right_entry, entry, Matrix.smul_apply, h]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : ComplexBlocks →ₐ[ℂ] Module.End ℂ V)

/-- A block's first coordinate, with its entire multiplicity. -/
def Fiber (s : Fin 4) : Submodule ℂ V where
  carrier := {x | ρ (E s 0 0) x = x}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' c x hx := (map_smul _ c x).trans (congrArg (c • ·) hx)

abbrev Charts := ∀ s : Fin 4, Fin 16 → Fiber ρ s

def analyze (x : V) : Charts ρ := fun s i =>
  ⟨ρ (E s 0 i) x, by
    change ρ (E s 0 0) (ρ (E s 0 i) x) = _
    rw [← Module.End.mul_apply, ← map_mul, product, if_pos ⟨rfl, rfl⟩]⟩

def synthesize (z : Charts ρ) : V :=
  ∑ s : Fin 4, ∑ i : Fin 16, ρ (E s i 0) (z s i : V)

theorem synthesize_analyze (x : V) : synthesize ρ (analyze ρ x) = x := by
  simp only [synthesize, analyze, ← Module.End.mul_apply, ← map_mul, product, and_self,
    if_true]
  have h := congrArg (fun M : ComplexBlocks => ρ M x) diagonal
  simpa only [map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply] using h

theorem analyze_synthesize (z : Charts ρ) : analyze ρ (synthesize ρ z) = z := by
  funext s i
  apply Subtype.ext
  change ρ (E s 0 i) (synthesize ρ z) = _
  simp only [synthesize, map_sum, ← Module.End.mul_apply, ← map_mul, product]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single i]
    · rw [if_pos ⟨rfl, rfl⟩]
      exact (z s i).property
    · intro j _ h
      simp [Ne.symm h]
    · simp
  · intro t _ h
    simp [Ne.symm h]
  · simp

/-- All sixteen coordinates in a block take values in one common space. -/
def decomposition : V ≃ₗ[ℂ] Charts ρ where
  toFun := analyze ρ
  invFun := synthesize ρ
  left_inv := synthesize_analyze ρ
  right_inv := analyze_synthesize ρ
  map_add' x y := by
    funext s i
    exact Subtype.ext (map_add (ρ (E s 0 i)) x y)
  map_smul' c x := by
    funext s i
    exact Subtype.ext (map_smul (ρ (E s 0 i)) c x)

/-- In the recovered coordinates the action uses exactly the given matrix entries. -/
theorem action_in_coordinates (M : ComplexBlocks) (x : V) (s : Fin 4) (i : Fin 16) :
    analyze ρ (ρ M x) s i = ∑ j : Fin 16, M s i j • analyze ρ x s j := by
  apply Subtype.ext
  change ρ (E s 0 i) (ρ M x) = _
  rw [← Module.End.mul_apply, ← map_mul, row, map_sum, LinearMap.sum_apply]
  simp [analyze]

end RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates
