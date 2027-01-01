import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def tilesA : Matrix (Fin 5) (Fin 3) ℂ := fun k j =>
  if k = 0 then (if j = 0 then 1 else 0) else
  if k = 1 then (if j = 0 then 1 else if j = 1 then -1 else 0) else
  if k = 2 then (if j = 2 then 1 else 0) else
  if k = 3 then (if j = 1 then 1 else if j = 2 then -1 else 0) else 1

def tilesB : Matrix (Fin 5) (Fin 3) ℂ := fun k j =>
  if k = 0 then (if j = 0 then 1 else if j = 1 then -1 else 0) else
  if k = 1 then (if j = 2 then 1 else 0) else
  if k = 2 then (if j = 1 then 1 else if j = 2 then -1 else 0) else
  if k = 3 then (if j = 0 then 1 else 0) else 1

def tripleRows (V : Matrix (Fin 5) (Fin 3) ℂ) (i j k : Fin 5) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun r c => if r = 0 then V i c else if r = 1 then V j c else V k c

theorem tilesA_three_det (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (tripleRows tilesA i j k).det ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.ext_iff, tripleRows, tilesA, Matrix.det_fin_three] at *

theorem tilesB_three_det (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (tripleRows tilesB i j k).det ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.ext_iff, tripleRows, tilesB, Matrix.det_fin_three] at *

theorem tilesA_three_zero (a : Fin 3 → ℂ) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : tilesA i ⬝ᵥ a = 0) (hj : tilesA j ⬝ᵥ a = 0) (hk : tilesA k ⬝ᵥ a = 0) :
    a = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (tilesA_three_det i j k hij hik hjk)
  ext r
  fin_cases r
  · simpa [Matrix.mulVec, tripleRows] using hi
  · simpa [Matrix.mulVec, tripleRows] using hj
  · simpa [Matrix.mulVec, tripleRows] using hk

theorem tilesB_three_zero (a : Fin 3 → ℂ) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : tilesB i ⬝ᵥ a = 0) (hj : tilesB j ⬝ᵥ a = 0) (hk : tilesB k ⬝ᵥ a = 0) :
    a = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (tilesB_three_det i j k hij hik hjk)
  ext r
  fin_cases r
  · simpa [Matrix.mulVec, tripleRows] using hi
  · simpa [Matrix.mulVec, tripleRows] using hj
  · simpa [Matrix.mulVec, tripleRows] using hk

theorem tiles_unextendible_algebra (a b : Fin 3 → ℂ)
    (h : ∀ k, (tilesA k ⬝ᵥ a) * (tilesB k ⬝ᵥ b) = 0) : a = 0 ∨ b = 0 := by
  rcases mul_eq_zero.mp (h 0) with h0 | h0 <;>
    rcases mul_eq_zero.mp (h 1) with h1 | h1 <;>
    rcases mul_eq_zero.mp (h 2) with h2 | h2 <;>
    rcases mul_eq_zero.mp (h 3) with h3 | h3 <;>
    rcases mul_eq_zero.mp (h 4) with h4 | h4
  · exact Or.inl (tilesA_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inl (tilesA_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inl (tilesA_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inl (tilesA_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inl (tilesA_three_zero _ 0 1 3
      (by decide) (by decide) (by decide) h0 h1 h3)
  · exact Or.inl (tilesA_three_zero _ 0 1 3
      (by decide) (by decide) (by decide) h0 h1 h3)
  · exact Or.inl (tilesA_three_zero _ 0 1 4
      (by decide) (by decide) (by decide) h0 h1 h4)
  · exact Or.inr (tilesB_three_zero _ 2 3 4
      (by decide) (by decide) (by decide) h2 h3 h4)
  · exact Or.inl (tilesA_three_zero _ 0 2 3
      (by decide) (by decide) (by decide) h0 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 0 2 3
      (by decide) (by decide) (by decide) h0 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 0 2 4
      (by decide) (by decide) (by decide) h0 h2 h4)
  · exact Or.inr (tilesB_three_zero _ 1 3 4
      (by decide) (by decide) (by decide) h1 h3 h4)
  · exact Or.inl (tilesA_three_zero _ 0 3 4
      (by decide) (by decide) (by decide) h0 h3 h4)
  · exact Or.inr (tilesB_three_zero _ 1 2 4
      (by decide) (by decide) (by decide) h1 h2 h4)
  · exact Or.inr (tilesB_three_zero _ 1 2 3
      (by decide) (by decide) (by decide) h1 h2 h3)
  · exact Or.inr (tilesB_three_zero _ 1 2 3
      (by decide) (by decide) (by decide) h1 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 1 2 3
      (by decide) (by decide) (by decide) h1 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 1 2 3
      (by decide) (by decide) (by decide) h1 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 1 2 4
      (by decide) (by decide) (by decide) h1 h2 h4)
  · exact Or.inr (tilesB_three_zero _ 0 3 4
      (by decide) (by decide) (by decide) h0 h3 h4)
  · exact Or.inl (tilesA_three_zero _ 1 3 4
      (by decide) (by decide) (by decide) h1 h3 h4)
  · exact Or.inr (tilesB_three_zero _ 0 2 4
      (by decide) (by decide) (by decide) h0 h2 h4)
  · exact Or.inr (tilesB_three_zero _ 0 2 3
      (by decide) (by decide) (by decide) h0 h2 h3)
  · exact Or.inr (tilesB_three_zero _ 0 2 3
      (by decide) (by decide) (by decide) h0 h2 h3)
  · exact Or.inl (tilesA_three_zero _ 2 3 4
      (by decide) (by decide) (by decide) h2 h3 h4)
  · exact Or.inr (tilesB_three_zero _ 0 1 4
      (by decide) (by decide) (by decide) h0 h1 h4)
  · exact Or.inr (tilesB_three_zero _ 0 1 3
      (by decide) (by decide) (by decide) h0 h1 h3)
  · exact Or.inr (tilesB_three_zero _ 0 1 3
      (by decide) (by decide) (by decide) h0 h1 h3)
  · exact Or.inr (tilesB_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inr (tilesB_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inr (tilesB_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)
  · exact Or.inr (tilesB_three_zero _ 0 1 2
      (by decide) (by decide) (by decide) h0 h1 h2)

theorem product_inner {A B : Type*} [Fintype A] [Fintype B]
    (u a : A → ℂ) (v b : B → ℂ) :
    star (productVector u v) ⬝ᵥ productVector a b =
      (star u ⬝ᵥ a) * (star v ⬝ᵥ b) := by
  simp only [dotProduct, Pi.star_apply, productVector, StarMul.star_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tilesA_star (k : Fin 5) : star (tilesA k) = tilesA k := by
  ext j
  fin_cases k <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Pi.star_apply, tilesA, Matrix.vecCons, Fin.cons, Fin.cases]

theorem tilesB_star (k : Fin 5) : star (tilesB k) = tilesB k := by
  ext j
  fin_cases k <;> fin_cases j <;>
    norm_num [Fin.ext_iff, Pi.star_apply, tilesB, Matrix.vecCons, Fin.cons, Fin.cases]

def tileProduct (k : Fin 5) : Fin 3 × Fin 3 → ℂ :=
  productVector (tilesA k) (tilesB k)

theorem tiles_unextendible (a b : Fin 3 → ℂ)
    (h : ∀ k, star (tileProduct k) ⬝ᵥ productVector a b = 0) :
    a = 0 ∨ b = 0 := by
  apply tiles_unextendible_algebra a b
  intro k
  have ha : star (tilesA k) = tilesA k := tilesA_star k
  have hb : star (tilesB k) = tilesB k := tilesB_star k
  simpa only [tileProduct, product_inner, ha, hb] using h k

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
