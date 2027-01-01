import Mathlib

namespace RecognitionPhysics.Unification.NativeBlockGaugeCommutant

open Matrix
noncomputable section

variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]

def sectorScalar (z : S → ℂ) : Matrix (I × S) (I × S) ℂ :=
  Matrix.diagonal (fun x => z x.2)

def PreservesBlocksPointwise (T : Matrix (I × S) (I × S) ℂ) : Prop :=
  ∀ B : S → Matrix I I ℂ, T * blockDiagonal B = blockDiagonal B * T

theorem sectorScalar_commutes (z : S → ℂ) (B : S → Matrix I I ℂ) :
    sectorScalar z * blockDiagonal B = blockDiagonal B * sectorScalar z := by
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases h : s = t
  · subst t
    simp [sectorScalar, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.blockDiagonal_apply, mul_comm]
  · simp [sectorScalar, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.blockDiagonal_apply, h]

theorem block_unit (s : S) (i j : I) :
    blockDiagonal (fun t => if t = s then Matrix.single i j (1 : ℂ) else 0) =
      Matrix.single (i,s) (j,s) 1 := by
  ext ⟨a,u⟩ ⟨b,v⟩
  by_cases huv : u = v
  · subst v
    by_cases hus : u = s
    · subst u
      simp [Matrix.blockDiagonal_apply, Matrix.single, Matrix.of_apply]
    · simp [Matrix.blockDiagonal_apply, Matrix.single, Matrix.of_apply, hus,
        Ne.symm hus]
  · simp [Matrix.blockDiagonal_apply, huv, Matrix.single, Matrix.of_apply]
    aesop

theorem pointwise_iff_sectorScalar [Nonempty I]
    (T : Matrix (I × S) (I × S) ℂ) :
    PreservesBlocksPointwise T ↔ ∃ z : S → ℂ, T = sectorScalar z := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  constructor
  · intro h
    have hu (s : S) (i j : I) :
        T * Matrix.single (i,s) (j,s) 1 = Matrix.single (i,s) (j,s) 1 * T := by
      simpa only [block_unit] using h (fun t => if t = s then Matrix.single i j 1 else 0)
    have hoff (x y : I × S) (hxy : x ≠ y) : T x y = 0 := by
      have he := congrArg (fun A => A x y) (hu y.2 y.1 y.1)
      simpa only [Matrix.mul_single_apply_same, mul_one,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hxy, zero_mul] using he
    have hdiag (i : I) (s : S) : T (i,s) (i,s) = T (i₀,s) (i₀,s) := by
      have he := congrArg (fun A => A (i,s) (i₀,s)) (hu s i i₀)
      simpa only [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
        mul_one, one_mul] using he
    refine ⟨fun s => T (i₀,s) (i₀,s), ?_⟩
    ext x y
    by_cases hxy : x = y
    · subst y
      simpa [sectorScalar] using hdiag x.1 x.2
    · simp [sectorScalar, Matrix.diagonal_apply, hxy, hoff x y hxy]
  · rintro ⟨z,rfl⟩
    exact sectorScalar_commutes z

theorem sectorScalar_injective [Nonempty I] :
    Function.Injective (sectorScalar (I := I) (S := S)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  intro z w h
  funext s
  simpa [sectorScalar] using congrArg (fun A => A (i,s) (i,s)) h

theorem sectorScalar_mul (z w : S → ℂ) :
    sectorScalar (I := I) z * sectorScalar w = sectorScalar (z*w) := by
  simp [sectorScalar, Matrix.diagonal_mul_diagonal]

theorem sectorScalar_gram (z : S → ℂ) :
    (sectorScalar (I := I) z)ᴴ * sectorScalar z =
      sectorScalar (fun s => star (z s) * z s) := by
  simp [sectorScalar, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]

theorem sectorScalar_unitary_iff [Nonempty I] (z : S → ℂ) :
    (sectorScalar (I := I) z)ᴴ * sectorScalar z = 1 ↔
      ∀ s, star (z s) * z s = 1 := by
  rw [sectorScalar_gram]
  have hone : (1 : Matrix (I × S) (I × S) ℂ) = sectorScalar (fun _ => 1) := by
    simp [sectorScalar]
  rw [hone, sectorScalar_injective.eq_iff]
  exact funext_iff

theorem invisible_unitary_iff [Nonempty I]
    (U : Matrix (I × S) (I × S) ℂ) :
    PreservesBlocksPointwise U ∧ Uᴴ * U = 1 ↔
      ∃ z : S → ℂ, (∀ s, star (z s) * z s = 1) ∧ U = sectorScalar z := by
  rw [pointwise_iff_sectorScalar]
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z, (sectorScalar_unitary_iff z).mp hz, rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩, (sectorScalar_unitary_iff z).mpr hz⟩

theorem scalar_conjugation [Nonempty I] (z : S → ℂ)
    (hz : ∀ s, star (z s) * z s = 1) (B : S → Matrix I I ℂ) :
    (sectorScalar z)ᴴ * blockDiagonal B * sectorScalar z = blockDiagonal B := by
  rw [Matrix.mul_assoc, ← sectorScalar_commutes z B]
  simp only [← Matrix.mul_assoc, (sectorScalar_unitary_iff z).mpr hz, one_mul]

end
end RecognitionPhysics.Unification.NativeBlockGaugeCommutant
