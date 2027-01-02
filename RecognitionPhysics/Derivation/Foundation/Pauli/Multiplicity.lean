import RecognitionPhysics.Derivation.Foundation.Pauli.BlockCoordinates

/-!
# What faithfulness fixes

Each block's first coordinate space must be nonzero for an action to be faithful. The smallest
possible finite dimension is 64. The regular action is faithful as well.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity

open BlockCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : ComplexBlocks →ₐ[ℂ] Module.End ℂ V)

theorem nonzero_corner (s : Fin 4) : E s 0 0 ≠ 0 := by
  intro h
  have a := congrArg (fun M : ComplexBlocks => M s 0 0) h
  simp [entry] at a

theorem faithful_iff : Function.Injective ρ ↔ ∀ s, Nontrivial (Fiber ρ s) := by
  constructor
  · intro h s
    by_contra hn
    haveI : Subsingleton (Fiber ρ s) := not_nontrivial_iff_subsingleton.mp hn
    apply nonzero_corner s
    apply h
    ext x
    rw [map_zero, LinearMap.zero_apply]
    exact congrArg Subtype.val (Subsingleton.elim (analyze ρ x s 0) 0)
  · intro h M N eq
    funext s
    ext i j
    haveI := h s
    obtain ⟨z, hz⟩ := exists_ne (0 : Fiber ρ s)
    have hx : (z : V) ≠ 0 := fun he => hz (Subtype.ext he)
    have obs := congrArg (fun B : Module.End ℂ V =>
      ρ (E s 0 i) * B * ρ (E s j 0)) eq
    simp only [← map_mul, corner, map_smul] at obs
    have hv := congrArg (fun B : Module.End ℂ V => B (z : V)) obs
    have proj : ρ (E s 0 0) (z : V) = z := z.property
    simp only [LinearMap.smul_apply, proj] at hv
    exact smul_left_injective ℂ hx hv

theorem rank_formula [FiniteDimensional ℂ V] :
    Module.finrank ℂ V = ∑ s : Fin 4, 16 * Module.finrank ℂ (Fiber ρ s) := by
  rw [(decomposition ρ).finrank_eq]
  unfold Charts
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype]

theorem sharp_bound [FiniteDimensional ℂ V] (h : Function.Injective ρ) :
    64 ≤ Module.finrank ℂ V ∧
      (Module.finrank ℂ V = 64 ↔ ∀ s, Module.finrank ℂ (Fiber ρ s) = 1) := by
  have pos : ∀ s, 0 < Module.finrank ℂ (Fiber ρ s) := by
    intro s
    haveI := (faithful_iff ρ).mp h s
    exact Module.finrank_pos
  rw [rank_formula ρ]
  have h0 := pos 0
  have h1 := pos 1
  have h2 := pos 2
  have h3 := pos 3
  constructor
  · rw [Fin.sum_univ_four]
    omega
  constructor
  · intro he s
    have le : ∀ i : Fin 4, i ∈ Finset.univ →
        16 ≤ 16 * Module.finrank ℂ (Fiber ρ i) := by
      intro i _
      have := pos i
      omega
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (by rw [he]; simp)
    have hs := eq s (Finset.mem_univ s)
    omega
  · intro he
    simp [he]

abbrev Columns := Fin 4 → Fin 16 → ℂ

def onColumns (M : ComplexBlocks) : Module.End ℂ Columns where
  toFun x s := (M s).mulVec (x s)
  map_add' x y := by funext s; exact Matrix.mulVec_add _ _ _
  map_smul' c x := by funext s; simp [Matrix.mulVec_smul]

def standard : ComplexBlocks →ₐ[ℂ] Module.End ℂ Columns where
  toFun := onColumns
  map_one' := by
    ext x s i
    simp [onColumns]
  map_mul' M N := by
    ext x s i
    simp [onColumns, Module.End.mul_apply, Matrix.mulVec_mulVec]
  map_zero' := by
    ext x s i
    simp [onColumns]
  map_add' M N := by
    ext x s i
    simp [onColumns, Matrix.add_mulVec]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x s i
    simp [onColumns, Matrix.smul_mulVec]

theorem sharp_example :
    Function.Injective standard ∧ Module.finrank ℂ Columns = 64 := by
  constructor
  · intro M N h
    funext s
    ext i j
    have h1 := congrArg (fun T : Module.End ℂ Columns =>
      T (fun _ => Pi.single j 1) s i) h
    simpa [standard, onColumns, Matrix.mulVec_single] using h1
  · simp [Columns, Module.finrank_pi_fintype]

theorem larger_example :
    Function.Injective (Algebra.lmul ℂ ComplexBlocks) ∧
      Module.finrank ℂ ComplexBlocks = 1024 := by
  refine ⟨?_, complexBlocks_finrank⟩
  intro M N h
  have h1 := congrArg (fun T : Module.End ℂ ComplexBlocks => T 1) h
  simpa using h1

end RecognitionPhysics.Derivation.Foundation.Pauli.Multiplicity
