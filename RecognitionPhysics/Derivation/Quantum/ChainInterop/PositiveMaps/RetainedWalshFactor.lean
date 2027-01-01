import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped Kronecker

abbrev WalshCell := (Fin 2 × Fin 2) × (Fin 4 × Fin 4)
abbrev WalshSector := Fin 16 × Fin 4
abbrev WalshOneRow := Fin 2 × Fin 4
abbrev WalshOneColumn := Fin 2 × (Fin 2 × Fin 2)

def walshRows : WalshCell ≃ WalshOneRow × WalshOneRow where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def walshColumns : WalshSector ≃ WalshOneColumn × WalshOneColumn where
  toFun x :=
    ((⟨x.1.val / 8, by have := x.1.isLt; omega⟩,
      (⟨(x.1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩,
       ⟨x.2.val / 2, by have := x.2.isLt; omega⟩)),
     (⟨(x.1.val / 4) % 2, Nat.mod_lt _ (by decide)⟩,
      (⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩,
       ⟨x.2.val % 2, Nat.mod_lt _ (by decide)⟩)))
  invFun x :=
    (⟨8*x.1.1.val + 4*x.2.1.val + 2*x.1.2.1.val + x.2.2.1.val, by
       have := x.1.1.isLt; have := x.2.1.isLt
       have := x.1.2.1.isLt; have := x.2.2.1.isLt; omega⟩,
     ⟨2*x.1.2.2.val + x.2.2.2.val, by
       have := x.1.2.2.isLt; have := x.2.2.2.isLt; omega⟩)
  left_inv x := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;>
      have := x.1.isLt <;> have := x.2.isLt <;> omega
  right_inv x := by
    rcases x with ⟨⟨a, ⟨i, s⟩⟩, ⟨b, ⟨j, t⟩⟩⟩
    have := a.isLt; have := b.isLt; have := i.isLt
    have := j.isLt; have := s.isLt; have := t.isLt
    ext <;> dsimp <;> omega

def walshOneNumerator : Matrix WalshOneRow WalshOneColumn ℤ := fun x v =>
  if x.1.val = v.1.val ∧ x.2.val % 2 = v.2.1.val then
    if v.2.2.val = 1 ∧ 2 ≤ x.2.val then -1 else 1
  else 0

theorem walshOne_left :
    walshOneNumerator * walshOneNumerator.transpose = (2 : ℤ) • 1 := by
  decide +kernel

theorem walshOne_right :
    walshOneNumerator.transpose * walshOneNumerator = (2 : ℤ) • 1 := by
  decide +kernel

theorem walshOne_half_cycle : ∀ (x : WalshOneRow) (v : WalshOneColumn),
    walshOneNumerator (x.1, x.2 + 2) v =
      (if v.2.2.val = 0 then (1 : ℤ) else -1) * walshOneNumerator x v := by
  decide +kernel

def retainedWalshNumerator : Matrix WalshCell WalshSector ℤ :=
  (walshOneNumerator ⊗ₖ walshOneNumerator).submatrix walshRows walshColumns

theorem retainedWalsh_left :
    retainedWalshNumerator * retainedWalshNumerator.transpose = (4 : ℤ) • 1 := by
  rw [retainedWalshNumerator, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, walshOne_left]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.one_kronecker_one, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]
  norm_num

theorem retainedWalsh_right :
    retainedWalshNumerator.transpose * retainedWalshNumerator = (4 : ℤ) • 1 := by
  rw [retainedWalshNumerator, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, walshOne_right]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    Matrix.one_kronecker_one, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]
  norm_num

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
