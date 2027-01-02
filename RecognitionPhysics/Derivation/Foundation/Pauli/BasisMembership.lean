import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases00
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases01
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases02
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases03
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases04
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases05
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases06
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases07
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases08
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases09
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases10
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases11
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases12
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases13
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases14
import RecognitionPhysics.Derivation.Foundation.Pauli.BasisCases15

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
open NativeFiniteReadAlgebraTools
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (S : Subalgebra ℂ A) (f : BlockInt →+* A)
variable (hgen : ∀ g : Fin 15, f (generator g) ∈ S)
include hgen

theorem basis_mem (i : Fin 1024) : f (basis i) ∈ S := by
  let t : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have hq : i.val / 64 < 16 := by have := i.isLt; omega
  interval_cases h : i.val / 64
  · have hi : i = (⟨64 * 0 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_00_mem S f hgen t
  · have hi : i = (⟨64 * 1 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_01_mem S f hgen t
  · have hi : i = (⟨64 * 2 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_02_mem S f hgen t
  · have hi : i = (⟨64 * 3 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_03_mem S f hgen t
  · have hi : i = (⟨64 * 4 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_04_mem S f hgen t
  · have hi : i = (⟨64 * 5 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_05_mem S f hgen t
  · have hi : i = (⟨64 * 6 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_06_mem S f hgen t
  · have hi : i = (⟨64 * 7 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_07_mem S f hgen t
  · have hi : i = (⟨64 * 8 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_08_mem S f hgen t
  · have hi : i = (⟨64 * 9 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_09_mem S f hgen t
  · have hi : i = (⟨64 * 10 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_10_mem S f hgen t
  · have hi : i = (⟨64 * 11 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_11_mem S f hgen t
  · have hi : i = (⟨64 * 12 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_12_mem S f hgen t
  · have hi : i = (⟨64 * 13 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_13_mem S f hgen t
  · have hi : i = (⟨64 * 14 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_14_mem S f hgen t
  · have hi : i = (⟨64 * 15 + t.val, by have := t.isLt; omega⟩ : Fin 1024) := by
      apply Fin.ext
      dsimp [t]
      omega
    simpa only [← hi] using basis_block_15_mem S f hgen t

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
