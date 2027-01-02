import RecognitionPhysics.Derivation.Foundation.Pauli.Membership

/-!
# Matrix units from four bit flips and six diagonal signs

Each sign selects the chosen half of the current diagonal support.
Six selections leave one position in one block. Right multiplication by
a flip changes the column of that matrix unit and preserves its row.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.Pauli

open NativeRetainedPauliCertificate

/-- One integer matrix unit in a single block. -/
def blockUnit (s : Fin 4) (i j : Fin 16) : BlockInt :=
  fun t x y => if t = s ∧ x = i ∧ y = j then 1 else 0

/-- Four position flips, the four corresponding signs and two block signs. -/
def bitMatrix : Fin 10 → BlockInt :=
  ![occupation_first_X, occupation_second_X, residue_first_X, residue_second_X,
    occupation_first_Z, occupation_second_Z, residue_first_Z, residue_second_Z,
    central_first, central_second]

def positionBit (weight : ℕ) (_ : Fin 4) (i : Fin 16) : ℕ := i.val / weight % 2

def blockBit (weight : ℕ) (s : Fin 4) (_ : Fin 16) : ℕ := s.val / weight % 2

def signMatrix (b : Fin 4 → Fin 16 → ℕ) : BlockInt :=
  fun s i j => if i = j then (if b s i = 0 then 1 else -1) else 0

/-- Doubled projection onto the positions whose sign agrees with that of (s,i). -/
def selector (b : Fin 4 → Fin 16 → ℕ) (s : Fin 4) (i : Fin 16) : BlockInt :=
  if b s i = 0 then 1 + signMatrix b else 1 - signMatrix b

theorem mul_selector_apply (M : BlockInt) (b : Fin 4 → Fin 16 → ℕ)
    (s t : Fin 4) (i x y : Fin 16) :
    (M * selector b s i) t x y =
      if b t y = 0 ↔ b s i = 0 then M t x y * 2 else 0 := by
  have h : selector b s i t = Matrix.diagonal
      (fun z => if b t z = 0 ↔ b s i = 0 then (2 : ℤ) else 0) := by
    ext u v
    by_cases he : u = v
    · subst v
      by_cases hs : b s i = 0 <;> by_cases ht : b t u = 0 <;>
        norm_num [selector, signMatrix, hs, ht, Matrix.diagonal_apply]
    · by_cases hs : b s i = 0 <;> simp [selector, signMatrix, hs, he]
  rw [Pi.mul_apply, h, Matrix.mul_diagonal]
  split <;> simp

/-- The signs select one diagonal matrix unit with multiplier 2⁶. -/
def signedProduct (s : Fin 4) (i : Fin 16) : BlockInt :=
  1 * selector (positionBit 1) s i * selector (positionBit 2) s i *
    selector (positionBit 4) s i * selector (positionBit 8) s i *
    selector (blockBit 1) s i * selector (blockBit 2) s i

theorem signedProduct_eq (s : Fin 4) (i : Fin 16) :
    signedProduct s i = (64 : ℤ) • blockUnit s i i := by
  have eq4 : ∀ a b : Fin 4,
      ((a.val / 2 % 2 = 0 ↔ b.val / 2 % 2 = 0) ∧
       (a.val / 1 % 2 = 0 ↔ b.val / 1 % 2 = 0)) ↔ a = b := by decide +kernel
  have eq16 : ∀ a b : Fin 16,
      ((a.val / 8 % 2 = 0 ↔ b.val / 8 % 2 = 0) ∧
       (a.val / 4 % 2 = 0 ↔ b.val / 4 % 2 = 0) ∧
       (a.val / 2 % 2 = 0 ↔ b.val / 2 % 2 = 0) ∧
       (a.val / 1 % 2 = 0 ↔ b.val / 1 % 2 = 0)) ↔ a = b := by decide +kernel
  funext t
  ext x y
  simp only [signedProduct, mul_selector_apply, Pi.one_apply, Matrix.one_apply,
    ite_mul, zero_mul, ← ite_and, blockBit, positionBit, blockUnit, Pi.smul_apply,
    Matrix.smul_apply, smul_ite, smul_zero]
  congr 1
  · apply propext
    constructor
    · rintro ⟨a, b, c, d, e, f, hxy⟩
      have hy := (eq16 y i).mp ⟨c, d, e, f⟩
      exact ⟨(eq4 t s).mp ⟨a, b⟩, hxy.trans hy, hy⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp

/-- Permutation of columns obtained by toggling all bits in the mask. -/
def flip (k : Fin 16) : BlockInt :=
  fun _ i j => if j.val = Nat.xor i.val k.val then 1 else 0

def flipped (k j : Fin 16) : Fin 16 :=
  ⟨Nat.xor j.val k.val, (by
    have h : ∀ a b : Fin 16, Nat.xor a.val b.val < 16 := by decide +kernel
    exact h j k)⟩

theorem blockUnit_mul_flip (s : Fin 4) (i j k : Fin 16) :
    blockUnit s i j * flip k = blockUnit s i (flipped k j) := by
  funext t
  ext x y
  rw [Pi.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [blockUnit, flip, flipped, Fin.ext_iff]
    split_ifs <;> simp_all
  · intro l _ hl
    simp [blockUnit, hl]
  · simp

/-- At weights 8, 4, 2 and 1, set the chosen bit to the corresponding target bit. -/
def adjust (weight target j : Fin 16) : Fin 16 :=
  if j.val / weight.val % 2 = target.val / weight.val % 2 then j else flipped weight j

theorem adjust_four (i j : Fin 16) :
    adjust 1 j (adjust 2 j (adjust 4 j (adjust 8 j i))) = j := by
  revert i j
  decide +kernel

section Images

variable {A : Type*} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A) (f : BlockInt →+* A)

theorem diagonal_unit_mem (h : ∀ k : Fin 10, f (bitMatrix k) ∈ S)
    (s : Fin 4) (i : Fin 16) : f (blockUnit s i i) ∈ S := by
  have hsel (b : Fin 4 → Fin 16 → ℕ) (hb : f (signMatrix b) ∈ S) :
      f (selector b s i) ∈ S := by
    unfold selector
    split
    · rw [map_add, map_one]
      exact S.add_mem S.one_mem hb
    · rw [map_sub, map_one]
      exact S.sub_mem S.one_mem hb
  apply NativeFiniteReadAlgebraTools.normalized_integer_product_mem S f 64
    (blockUnit s i i) 1 (signedProduct s i) (by decide)
    (by rw [one_mul, signedProduct_eq]) (by rw [map_one]; exact S.one_mem)
  simp only [signedProduct, map_mul, map_one]
  repeat' apply S.mul_mem
  · exact S.one_mem
  · exact hsel _ (h 7)
  · exact hsel _ (h 6)
  · exact hsel _ (h 5)
  · exact hsel _ (h 4)
  · exact hsel _ (h 9)
  · exact hsel _ (h 8)

/-- The ten prescribed matrices suffice for every matrix unit, even after mapping. -/
theorem blockUnit_mem_of_bits (h : ∀ k : Fin 10, f (bitMatrix k) ∈ S)
    (s : Fin 4) (i j : Fin 16) : f (blockUnit s i j) ∈ S := by
  have step (w k : Fin 16) (hw : f (flip w) ∈ S) (hk : f (blockUnit s i k) ∈ S) :
      f (blockUnit s i (adjust w j k)) ∈ S := by
    unfold adjust
    split
    · exact hk
    · rw [← blockUnit_mul_flip, map_mul]
      exact S.mul_mem hk hw
  have h0 := diagonal_unit_mem S f h s i
  have h1 := step 8 _ (h 0) h0
  have h2 := step 4 _ (h 1) h1
  have h3 := step 2 _ (h 2) h2
  have h4 := step 1 _ (h 3) h3
  rwa [adjust_four] at h4

theorem bitMatrix_mem_of_generators (h : ∀ g : Fin 15, f (generator g) ∈ S)
    (k : Fin 10) : f (bitMatrix k) ∈ S := by
  fin_cases k
  · exact occupation_first_X_mem S f h
  · exact occupation_second_X_mem S f h
  · exact residue_first_X_mem S f h
  · exact residue_second_X_mem S f h
  · exact occupation_first_Z_mem S f h
  · exact occupation_second_Z_mem S f h
  · exact residue_first_Z_mem S f h
  · exact residue_second_Z_mem S f h
  · exact central_first_mem S f h
  · exact central_second_mem S f h

theorem blockUnit_mem_of_generators (h : ∀ g : Fin 15, f (generator g) ∈ S)
    (s : Fin 4) (i j : Fin 16) : f (blockUnit s i j) ∈ S :=
  blockUnit_mem_of_bits S f (bitMatrix_mem_of_generators S f h) s i j

end Images

/-- Four 16 by 16 complex matrices, with matrix multiplication in each block. -/
abbrev ComplexBlocks := Fin 4 → Matrix (Fin 16) (Fin 16) ℂ

/-- Extend integer entries to complex entries in all four blocks. -/
def complexify : BlockInt →+* ComplexBlocks where
  toFun M s := (Int.castRingHom ℂ).mapMatrix (M s)
  map_one' := by funext s; exact map_one (Int.castRingHom ℂ).mapMatrix
  map_zero' := by funext s; exact map_zero (Int.castRingHom ℂ).mapMatrix
  map_add' M N := by funext s; exact map_add (Int.castRingHom ℂ).mapMatrix (M s) (N s)
  map_mul' M N := by funext s; exact map_mul (Int.castRingHom ℂ).mapMatrix (M s) (N s)

theorem complexify_apply (M : BlockInt) (s : Fin 4) (i j : Fin 16) :
    complexify M s i j = (M s i j : ℂ) := rfl

/-- Entrywise reconstruction permits independent coefficients in all four blocks. -/
theorem blockUnit_expansion (M : ComplexBlocks) :
    (∑ s : Fin 4, ∑ i : Fin 16, ∑ j : Fin 16, M s i j • complexify (blockUnit s i j)) = M := by
  funext t
  ext x y
  simp [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, complexify_apply, blockUnit,
    ite_and, mul_ite]

theorem eq_top_of_blockUnits (S : Subalgebra ℂ ComplexBlocks)
    (h : ∀ s i j, complexify (blockUnit s i j) ∈ S) : S = ⊤ := by
  apply top_unique
  intro M _
  rw [← blockUnit_expansion M]
  exact S.sum_mem fun s _ => S.sum_mem fun i _ => S.sum_mem fun j _ =>
    S.smul_mem (h s i j) (M s i j)

/-- The four flips and six signs generate the whole complex product algebra. -/
theorem bitMatrix_adjoin_eq_top :
    Algebra.adjoin ℂ (Set.range fun k => complexify (bitMatrix k)) = ⊤ := by
  apply eq_top_of_blockUnits
  apply blockUnit_mem_of_bits
  exact fun k => Algebra.subset_adjoin ⟨k, rfl⟩

/-- The fifteen supplied integer matrices generate all four complex blocks. -/
theorem generator_adjoin_eq_top :
    Algebra.adjoin ℂ (Set.range fun k => complexify (generator k)) = ⊤ := by
  apply eq_top_of_blockUnits
  apply blockUnit_mem_of_generators
  exact fun k => Algebra.subset_adjoin ⟨k, rfl⟩

/-- Containment of the fifteen images is equivalent to containment of the entire
integer ring image. The ambient complex algebra may be larger than this image. -/
theorem generator_mem_iff_all {A : Type*} [Ring A] [Algebra ℂ A]
    (S : Subalgebra ℂ A) (f : BlockInt →+* A) :
    (∀ g : Fin 15, f (generator g) ∈ S) ↔ ∀ M : BlockInt, f M ∈ S := by
  refine ⟨fun h M => ?_, fun h g => h (generator g)⟩
  have expansion :
      (∑ s : Fin 4, ∑ i : Fin 16, ∑ j : Fin 16, M s i j • blockUnit s i j) = M := by
    funext t
    ext x y
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply]
    simp [blockUnit, ite_and, mul_ite]
  rw [← expansion]
  simp only [map_sum, map_zsmul]
  refine S.sum_mem fun s _ => S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  simpa only [Int.cast_smul_eq_zsmul] using
    S.smul_mem (blockUnit_mem_of_generators S f h s i j) (M s i j : ℂ)

abbrev Entry := Fin 4 × Fin 16 × Fin 16

/-- Coordinates indexed by block, row and column. -/
def coordinates : ComplexBlocks ≃ₗ[ℂ] (Entry → ℂ) where
  toFun M p := M p.1 p.2.1 p.2.2
  invFun c s i j := c (s, i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix-unit basis indexed by block, row and column. -/
def unitBasis : Module.Basis Entry ℂ ComplexBlocks :=
  (Pi.basisFun ℂ Entry).map coordinates.symm

theorem unitBasis_apply (s : Fin 4) (i j : Fin 16) :
    unitBasis (s, i, j) = complexify (blockUnit s i j) := by
  funext t
  ext x y
  simp [unitBasis, coordinates, Pi.basisFun_apply, Pi.single_apply, complexify_apply,
    blockUnit, Prod.mk.injEq]

theorem complexBlocks_finrank : Module.finrank ℂ ComplexBlocks = 1024 := by
  rw [Module.finrank_eq_card_basis unitBasis]
  norm_num [Entry]

end RecognitionPhysics.Derivation.Foundation.Pauli
