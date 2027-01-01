import Mathlib
import RecognitionPhysics.Quantum.SuGeneration

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace TwoChannelLieClosure

open Matrix Kronecker
open RecognitionPhysics.Quantum.SuGeneration

noncomputable section

abbrev M8 := Matrix (Fin 8) (Fin 8) ℂ
abbrev M64 := Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ

def sgn : Fin 8 → ℤ := ![1, -1, -1, 1, -1, 1, 1, -1]

def flip : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]

theorem flip_flip (a : Fin 8) : flip (flip a) = a := by fin_cases a <;> rfl
theorem flip_ne (a : Fin 8) : flip a ≠ a := by fin_cases a <;> decide
theorem sgn_flip (a : Fin 8) : sgn (flip a) = -sgn a := by fin_cases a <;> rfl
theorem sgn_mul_self (a : Fin 8) : sgn a * sgn a = 1 := by fin_cases a <;> rfl
theorem sgn_cases (a : Fin 8) : sgn a = 1 ∨ sgn a = -1 := by fin_cases a <;> simp [sgn]
theorem flip_eq_iff (a b : Fin 8) : flip a = b ↔ a = flip b := by
  constructor
  · rintro rfl; exact (flip_flip a).symm
  · rintro rfl; exact flip_flip b

theorem exists_same_sign (a b : Fin 8) : ∃ k, k ≠ a ∧ k ≠ b ∧ sgn k = sgn a := by
  fin_cases a <;> fin_cases b <;> decide
theorem exists_opp_sign (a b : Fin 8) : ∃ k, k ≠ a ∧ k ≠ b ∧ sgn k ≠ sgn a := by
  fin_cases a <;> fin_cases b <;> decide

theorem sgn_sub_ne_zero {a b : Fin 8} (h : sgn a ≠ sgn b) : (sgn a - sgn b : ℝ) ≠ 0 := by
  intro h0
  apply h
  have : (sgn a : ℝ) = sgn b := by linarith
  exact_mod_cast this

def S8 : M8 := Matrix.diagonal fun a => (sgn a : ℂ)

def F8 : M8 := Matrix.of fun i j => if j = flip i then (1 : ℂ) else 0

def X12 : M64 := S8 ⊗ₖ F8
def X21 : M64 := F8 ⊗ₖ S8

def ad (X Y : M64) : M64 :=
  (1 / 2 : ℂ) • (Y + X * Y * X) + (Complex.I / 2) • (X * Y - Y * X)

theorem S8_mul_single (i j : Fin 8) (x : ℂ) :
    S8 * single i j x = single i j ((sgn i : ℂ) * x) := by
  ext a b
  simp only [S8, Matrix.diagonal_mul, single, of_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp

theorem single_mul_S8 (i j : Fin 8) (x : ℂ) :
    single i j x * S8 = single i j (x * (sgn j : ℂ)) := by
  ext a b
  simp only [S8, Matrix.mul_diagonal, single, of_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp

theorem F8_mul_single (i j : Fin 8) (x : ℂ) :
    F8 * single i j x = single (flip i) j x := by
  ext a b
  simp only [F8, Matrix.mul_apply, single, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (flip a)]
  simp only [Finset.mem_univ, if_true]
  by_cases h : i = flip a
  · subst h; simp [flip_flip]
  · have h' : flip i ≠ a := fun e => h ((flip_eq_iff i a).1 e)
    simp [h, h']

theorem single_mul_F8 (i j : Fin 8) (x : ℂ) :
    single i j x * F8 = single i (flip j) x := by
  ext a b
  simp only [F8, Matrix.mul_apply, single, of_apply, mul_ite, mul_one, mul_zero]
  have : ∀ k : Fin 8, (b = flip k) ↔ (k = flip b) := fun k => by
    rw [eq_comm, flip_eq_iff]
  simp_rw [this]
  rw [Finset.sum_ite_eq' Finset.univ (flip b)]
  simp only [Finset.mem_univ, if_true]
  by_cases h : j = flip b
  · subst h; simp [flip_flip]
  · have h' : flip j ≠ b := fun e => h ((flip_eq_iff j b).1 e)
    simp [h, h']

theorem S8_mul_S8 : S8 * S8 = 1 := by
  rw [S8, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h; simp [Matrix.diagonal, ← Int.cast_mul, sgn_mul_self]
  · simp [Matrix.diagonal, h]

theorem F8_mul_F8 : F8 * F8 = 1 := by
  ext a b
  simp only [F8, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (flip a)]
  simp only [Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp [flip_flip]
  · have : b ≠ flip (flip a) := by rw [flip_flip]; exact Ne.symm h
    simp [this, h]

theorem S8_conjTranspose : S8ᴴ = S8 := by
  rw [S8, Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  simp [Complex.conj_ofReal]

theorem F8_conjTranspose : F8ᴴ = F8 := by
  ext a b
  simp only [F8, Matrix.conjTranspose_apply, of_apply]
  have : (a = flip b) ↔ (b = flip a) := by rw [eq_comm, flip_eq_iff, eq_comm]
  by_cases h : b = flip a
  · subst h; simp [flip_flip]
  · have h' : ¬ a = flip b := fun e => h (this.1 e)
    simp [h, h']

theorem sub_kron (A B C : M8) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

theorem kron_sub (A B C : M8) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

theorem neg_kron (A C : M8) : (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply]

theorem kron_neg (A C : M8) : A ⊗ₖ (-C) = -(A ⊗ₖ C) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply]

theorem lie_kron (A B C D : M8) :
    ⁅A ⊗ₖ B, C ⊗ₖ D⁆ = (A * C) ⊗ₖ (B * D) - (C * A) ⊗ₖ (D * B) := by
  rw [Ring.lie_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem lie_kron_one_left (A C : M8) :
    ⁅A ⊗ₖ (1 : M8), C ⊗ₖ (1 : M8)⁆ = ⁅A, C⁆ ⊗ₖ (1 : M8) := by
  rw [lie_kron, Ring.lie_def, one_mul, sub_kron]

theorem lie_kron_one_right (B D : M8) :
    ⁅(1 : M8) ⊗ₖ B, (1 : M8) ⊗ₖ D⁆ = (1 : M8) ⊗ₖ ⁅B, D⁆ := by
  rw [lie_kron, Ring.lie_def, one_mul, kron_sub]

theorem lie_kron_left_one (A B D : M8) :
    ⁅A ⊗ₖ B, (1 : M8) ⊗ₖ D⁆ = A ⊗ₖ ⁅B, D⁆ := by
  rw [lie_kron, Ring.lie_def, mul_one, one_mul, kron_sub]

theorem lie_kron_right_one (A B C : M8) :
    ⁅A ⊗ₖ B, C ⊗ₖ (1 : M8)⁆ = ⁅A, C⁆ ⊗ₖ B := by
  rw [lie_kron, Ring.lie_def, mul_one, one_mul, sub_kron]

theorem X12_mul_X12 : X12 * X12 = 1 := by
  rw [X12, ← Matrix.mul_kronecker_mul, S8_mul_S8, F8_mul_F8, Matrix.one_kronecker_one]

theorem X21_mul_X21 : X21 * X21 = 1 := by
  rw [X21, ← Matrix.mul_kronecker_mul, S8_mul_S8, F8_mul_F8, Matrix.one_kronecker_one]

theorem X12_conjTranspose : X12ᴴ = X12 := by
  rw [X12, Matrix.conjTranspose_kronecker, S8_conjTranspose, F8_conjTranspose]

theorem X21_conjTranspose : X21ᴴ = X21 := by
  rw [X21, Matrix.conjTranspose_kronecker, S8_conjTranspose, F8_conjTranspose]

theorem ad_ad_eq (X : M64) (hX : X * X = 1) (Y : M64) : ad X (ad X Y) = X * Y * X := by
  have hX' : ∀ M : M64, X * (X * M) = M := fun M => by rw [← mul_assoc, hX, one_mul]
  simp only [ad, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hX, mul_one, hX']
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination ((1 / 2 : ℂ) * (Y i j - (X * (Y * X)) i j)) * Complex.I_sq

theorem I_smul_comm_eq (X : M64) (Y : M64) :
    Complex.I • (X * Y - Y * X) = (2 : ℝ) • ad X Y - Y - X * Y * X := by
  ext i j
  simp only [ad, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

theorem ad_eq_conj (X : M64) (hXh : Xᴴ = X) (Y : M64) :
    ad X Y = ((Real.sqrt 2 / 2 : ℝ) • (1 + Complex.I • X)) * Y *
      ((Real.sqrt 2 / 2 : ℝ) • (1 + Complex.I • X))ᴴ := by
  have hs : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_mul_div_comm, this]; norm_num
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hXh, star_trivial, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hs]
  simp only [ad, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, neg_smul, mul_neg, Complex.I_mul_I, neg_neg, neg_one_smul, one_smul,
    smul_add, smul_sub, smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, Complex.real_smul]
  push_cast
  ring

def Sym8 (a b : Fin 8) : M8 := single a b 1 + single b a 1

def P8 (a : Fin 8) : M8 := single a a 1

def cyc (i j k : Fin 8) : M8 := R i j + R j k + R k i

theorem Sym8_swap (a b : Fin 8) : Sym8 b a = Sym8 a b := by simp [Sym8, add_comm]

theorem I'_eq_I_smul_Sym8 (a b : Fin 8) : I' a b = Complex.I • Sym8 a b := by
  simp [I', Sym8, smul_add, Matrix.smul_single]

theorem sgn_mul_of_eq {a b : Fin 8} (h : sgn a = sgn b) : sgn a * sgn b = 1 := by
  rw [← h]; exact sgn_mul_self a

theorem sgn_mul_of_ne {a b : Fin 8} (h : sgn a ≠ sgn b) : sgn a * sgn b = -1 := by
  rcases sgn_cases a with ha | ha <;> rcases sgn_cases b with hb | hb <;>
    simp_all

theorem S8_R_S8 (a b : Fin 8) : S8 * R a b * S8 = ((sgn a * sgn b : ℤ) : ℂ) • R a b := by
  simp only [R, mul_add, add_mul, S8_mul_single, single_mul_S8, smul_add, Matrix.smul_single]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, single, of_apply, smul_eq_mul]
  push_cast
  split_ifs <;> ring

theorem lie_S8_R (a b : Fin 8) : ⁅S8, R a b⁆ = ((sgn a - sgn b : ℤ) : ℂ) • Sym8 a b := by
  simp only [Ring.lie_def, R, Sym8, mul_add, add_mul, S8_mul_single, single_mul_S8, smul_add,
    Matrix.smul_single]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single, of_apply,
    smul_eq_mul]
  push_cast
  split_ifs <;> ring

theorem lie_F8_R_flip (c : Fin 8) :
    ⁅F8, R c (flip c)⁆ = (2 : ℂ) • (P8 (flip c) - P8 c) := by
  simp only [Ring.lie_def, R, P8, mul_add, add_mul, F8_mul_single, single_mul_F8, flip_flip,
    smul_sub, Matrix.smul_single]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, single, of_apply]
  have := flip_ne c
  split_ifs <;> simp_all <;> ring

theorem lie_PP_R {c c₀ d : Fin 8} (h1 : c ≠ c₀) (h2 : c ≠ d) (h3 : c₀ ≠ d) :
    ⁅P8 c - P8 c₀, R c d⁆ = Sym8 c d := by
  simp only [P8, R, Sym8, Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add,
    single_mul_single_same, single_mul_single_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm,
    ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem lie_PP_R_same {c c₀ : Fin 8} (h1 : c ≠ c₀) :
    ⁅P8 c - P8 c₀, R c c₀⁆ = (2 : ℂ) • Sym8 c c₀ := by
  simp only [P8, R, Sym8, Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add,
    single_mul_single_same, single_mul_single_of_ne, h1, h1.symm, ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem lie_Sym8_R {a b : Fin 8} (h : a ≠ b) :
    ⁅Sym8 a b, R a b⁆ = (2 : ℂ) • (P8 b - P8 a) := by
  simp only [P8, R, Sym8, Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add,
    single_mul_single_same, single_mul_single_of_ne, h, h.symm, ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem Sym8_mul_PP {a b : Fin 8} (h : a ≠ b) : Sym8 a b * (P8 a - P8 b) = -R a b := by
  simp only [P8, R, Sym8, mul_sub, add_mul, single_mul_single_same, single_mul_single_of_ne,
    h, h.symm, ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem PP_mul_Sym8 {a b : Fin 8} (h : a ≠ b) : (P8 a - P8 b) * Sym8 a b = R a b := by
  simp only [P8, R, Sym8, sub_mul, mul_add, single_mul_single_same, single_mul_single_of_ne,
    h, h.symm, ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem Sym8_mul_Sym8 {c d e : Fin 8} (h1 : c ≠ d) (h2 : c ≠ e) (h3 : d ≠ e) :
    Sym8 c d * Sym8 c e = single d e 1 := by
  simp only [Sym8, add_mul, mul_add, single_mul_single_same, single_mul_single_of_ne, h1, h2, h3,
    h1.symm, h2.symm, h3.symm, ne_eq, not_false_eq_true]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, single, of_apply, smul_eq_mul]
  split_ifs <;> ring

theorem P8_mul_P8 (d : Fin 8) : P8 d * P8 d = P8 d := by
  simp [P8, single_mul_single_same]

theorem sum_PP (d : Fin 8) : ∑ e : Fin 8, (P8 e - P8 d) = 1 - (8 : ℂ) • P8 d := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ e : Fin 8, P8 e = 1 := by
    ext x y
    simp only [P8, Matrix.sum_apply, single, of_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  ext x y
  simp [P8, single, of_apply]

theorem cyc_conjTranspose (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (cyc i j k)ᴴ = -cyc i j k := by
  have h1 := (R_mem_su hij).1
  have h2 := (R_mem_su hjk).1
  have h3 := (R_mem_su hik.symm).1
  simp only [cyc, Matrix.conjTranspose_add, h1, h2, h3]
  abel

theorem cyc_trace (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (cyc i j k).trace = 0 := by
  simp only [cyc, Matrix.trace_add, (R_mem_su hij).2, (R_mem_su hjk).2,
    (R_mem_su hik.symm).2, add_zero]

theorem R_kron_P8 (a b c : Fin 8) : R a b ⊗ₖ P8 c = R (a, c) (b, c) := by
  simp only [R, P8, Matrix.add_kronecker, Matrix.single_kronecker_single, mul_one, neg_mul,
    one_mul]

theorem I_Sym8_kron_PP (a b c d : Fin 8) :
    Complex.I • (Sym8 a b ⊗ₖ (P8 c - P8 d)) = I' (a, c) (b, c) - I' (a, d) (b, d) := by
  simp only [Sym8, P8, I', kron_sub, Matrix.add_kronecker, Matrix.single_kronecker_single, mul_one,
    smul_sub, smul_add, Matrix.smul_single, smul_eq_mul]
  abel

theorem I_Sym8_kron_Sym8 (a b c d : Fin 8) :
    Complex.I • (Sym8 a b ⊗ₖ Sym8 c d) = I' (a, c) (b, d) + I' (a, d) (b, c) := by
  simp only [Sym8, I', Matrix.add_kronecker, Matrix.kronecker_add, Matrix.single_kronecker_single,
    mul_one, smul_add, Matrix.smul_single, smul_eq_mul]
  abel

theorem kron_sum (A : M8) (B : Fin 8 → M8) :
    A ⊗ₖ (∑ e, B e) = ∑ e, A ⊗ₖ B e := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem rsmul_eq (r : ℝ) (M : M64) : r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

theorem X12_conj_left (A : M8) : X12 * (A ⊗ₖ (1 : M8)) * X12 = (S8 * A * S8) ⊗ₖ (1 : M8) := by
  rw [X12, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, F8_mul_F8]

theorem X21_conj_right (A : M8) : X21 * ((1 : M8) ⊗ₖ A) * X21 = (1 : M8) ⊗ₖ (S8 * A * S8) := by
  rw [X21, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, F8_mul_F8]

theorem X12_comm_left (A : M8) : X12 * (A ⊗ₖ (1 : M8)) - (A ⊗ₖ (1 : M8)) * X12 = ⁅S8, A⁆ ⊗ₖ F8 := by
  rw [X12, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    Ring.lie_def, sub_kron]

theorem X21_comm_right (A : M8) : X21 * ((1 : M8) ⊗ₖ A) - ((1 : M8) ⊗ₖ A) * X21 = F8 ⊗ₖ ⁅S8, A⁆ := by
  rw [X21, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    Ring.lie_def, kron_sub]

def IsClosed (L : LieSubalgebra ℝ M64) : Prop :=
  (∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k →
      cyc i j k ⊗ₖ (1 : M8) ∈ L ∧ (1 : M8) ⊗ₖ cyc i j k ∈ L) ∧
  (∀ Y ∈ L, ad X12 Y ∈ L) ∧ (∀ Y ∈ L, ad X21 Y ∈ L)

def twoChannelAlgebra : LieSubalgebra ℝ M64 := sInf {L | IsClosed L}

section chain

variable {L : LieSubalgebra ℝ M64} (hL : IsClosed L)
include hL

theorem conj_mem (Y : M64) (hY : Y ∈ L) : X12 * Y * X12 ∈ L := by
  have := hL.2.1 _ (hL.2.1 Y hY)
  rwa [ad_ad_eq X12 X12_mul_X12] at this

theorem conj_mem' (Y : M64) (hY : Y ∈ L) : X21 * Y * X21 ∈ L := by
  have := hL.2.2 _ (hL.2.2 Y hY)
  rwa [ad_ad_eq X21 X21_mul_X21] at this

theorem comm_mem (Y : M64) (hY : Y ∈ L) : Complex.I • (X12 * Y - Y * X12) ∈ L := by
  rw [I_smul_comm_eq]
  exact L.sub_mem (L.sub_mem (L.smul_mem _ (hL.2.1 Y hY)) hY) (conj_mem hL Y hY)

theorem comm_mem' (Y : M64) (hY : Y ∈ L) : Complex.I • (X21 * Y - Y * X21) ∈ L := by
  rw [I_smul_comm_eq]
  exact L.sub_mem (L.sub_mem (L.smul_mem _ (hL.2.2 Y hY)) hY) (conj_mem' hL Y hY)

omit hL in

theorem so8_of_channel (ι : M8 → M64)
    (hadd : ∀ A B, ι (A + B) = ι A + ι B) (hsub : ∀ A B, ι (A - B) = ι A - ι B)
    (hsmul : ∀ (r : ℝ) A, ι (r • A) = r • ι A)
    (hlie : ∀ A B, ι ⁅A, B⁆ = ⁅ι A, ι B⁆)
    (hgen : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → ι (cyc i j k) ∈ L)
    (hconj : ∀ A, ι A ∈ L → ι (S8 * A * S8) ∈ L) :
    ∀ a b : Fin 8, a ≠ b → ι (R a b) ∈ L := by

  have same : ∀ a b : Fin 8, a ≠ b → sgn a = sgn b → ι (R a b) ∈ L := by
    intro a b hab hs
    obtain ⟨k, hka, hkb, hks⟩ := exists_opp_sign a b
    have h1 := hgen a b k hab (Ne.symm hkb) (Ne.symm hka)
    have h2 := hconj _ h1
    have hS : S8 * cyc a b k * S8 = R a b - R b k - R k a := by
      simp only [cyc, mul_add, add_mul, S8_R_S8]
      rw [sgn_mul_of_eq hs, sgn_mul_of_ne (fun h => hks (h.symm.trans hs.symm)),
        sgn_mul_of_ne hks]
      push_cast
      simp only [one_smul, neg_one_smul]
      abel
    rw [hS] at h2
    have h3 : R a b = (1 / 2 : ℝ) • (cyc a b k + (R a b - R b k - R k a)) := by
      rw [show cyc a b k + (R a b - R b k - R k a) = (2 : ℝ) • R a b by
        simp only [cyc]; rw [two_smul]; abel]
      rw [smul_smul]; norm_num
    rw [h3, hsmul, hadd]
    exact L.smul_mem _ (L.add_mem h1 h2)
  intro a b hab
  by_cases hs : sgn a = sgn b
  · exact same a b hab hs
  · obtain ⟨k, hka, hkb, hks⟩ := exists_same_sign a b
    have hak := same a k (Ne.symm hka) hks.symm
    have hc := hgen a k b (Ne.symm hka) hkb hab
    have hZ : ι (R k b + R b a) ∈ L := by
      have : R k b + R b a = cyc a k b - R a k := by simp only [cyc]; abel
      rw [this, hsub]; exact L.sub_mem hc hak
    have hW : ι (R a b + R k b) ∈ L := by
      have hbr : ⁅R a k, R k b + R b a⁆ = R a b + R k b := by
        rw [lie_add, lie_R_R (Ne.symm hka) hkb hab, R_swap a b, lie_neg, R_swap k a, neg_lie,
          lie_R_R hka hab hkb, neg_neg]
      rw [← hbr, hlie]
      exact L.lie_mem hak hZ
    have h3 : R a b = (1 / 2 : ℝ) • ((R a b + R k b) - (R k b + R b a)) := by
      rw [show (R a b + R k b) - (R k b + R b a) = (2 : ℝ) • R a b by
        rw [R_swap a b, two_smul]; abel]
      rw [smul_smul]; norm_num
    rw [h3, hsmul, hsub]
    exact L.smul_mem _ (L.sub_mem hW hZ)

omit hL in
theorem mem_of_int_smul {n : ℤ} (hn : n ≠ 0) {M : M64} (h : ((n : ℤ) : ℂ) • M ∈ L) :
    M ∈ L := by
  have h' : ((n : ℝ)) • M ∈ L := by rwa [rsmul_eq, Complex.ofReal_intCast]
  have := L.smul_mem ((n : ℝ)⁻¹) h'
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn), one_smul] at this

omit hL in
theorem mem_of_two_smul {M : M64} (h : (2 : ℂ) • M ∈ L) : M ∈ L := by
  apply mem_of_int_smul (n := 2) (by norm_num)
  simpa using h

omit hL in
theorem mem_of_eight_smul {M : M64} (h : (8 : ℂ) • M ∈ L) : M ∈ L := by
  apply mem_of_int_smul (n := 8) (by norm_num)
  simpa using h

theorem R_kron_one_mem : ∀ a b : Fin 8, a ≠ b → R a b ⊗ₖ (1 : M8) ∈ L :=
  so8_of_channel (L := L) (fun A => A ⊗ₖ (1 : M8))
    (fun A B => Matrix.add_kronecker A B 1) (fun A B => sub_kron A B 1)
    (fun r A => Matrix.smul_kronecker r A 1) (fun A B => (lie_kron_one_left A B).symm)
    (fun i j k hij hjk hik => (hL.1 i j k hij hjk hik).1)
    (fun A hA => by have := conj_mem hL _ hA; rwa [X12_conj_left] at this)

theorem one_kron_R_mem : ∀ c d : Fin 8, c ≠ d → (1 : M8) ⊗ₖ R c d ∈ L :=
  so8_of_channel (L := L) (fun A => (1 : M8) ⊗ₖ A)
    (fun A B => Matrix.kronecker_add 1 A B) (fun A B => kron_sub 1 A B)
    (fun r A => Matrix.kronecker_smul r 1 A) (fun A B => (lie_kron_one_right A B).symm)
    (fun i j k hij hjk hik => (hL.1 i j k hij hjk hik).2)
    (fun A hA => by have := conj_mem' hL _ hA; rwa [X21_conj_right] at this)

omit hL in
theorem ne_of_sgn_ne {a b : Fin 8} (h : sgn a ≠ sgn b) : a ≠ b := fun e => h (e ▸ rfl)

theorem I_Sym8_kron_F8_mem {a b : Fin 8} (h : sgn a ≠ sgn b) :
    Complex.I • (Sym8 a b ⊗ₖ F8) ∈ L := by
  have h1 := comm_mem hL _ (R_kron_one_mem hL a b (ne_of_sgn_ne h))
  rw [X12_comm_left, lie_S8_R, Matrix.smul_kronecker, smul_comm Complex.I] at h1
  refine mem_of_int_smul (n := sgn a - sgn b) ?_ h1
  intro h0; exact h (sub_eq_zero.1 h0)

theorem I_F8_kron_Sym8_mem {c d : Fin 8} (h : sgn c ≠ sgn d) :
    Complex.I • (F8 ⊗ₖ Sym8 c d) ∈ L := by
  have h1 := comm_mem' hL _ (one_kron_R_mem hL c d (ne_of_sgn_ne h))
  rw [X21_comm_right, lie_S8_R, Matrix.kronecker_smul, smul_comm Complex.I] at h1
  refine mem_of_int_smul (n := sgn c - sgn d) ?_ h1
  intro h0; exact h (sub_eq_zero.1 h0)

theorem I_Sym8_kron_PPflip_mem {a b : Fin 8} (h : sgn a ≠ sgn b) (c : Fin 8) :
    Complex.I • (Sym8 a b ⊗ₖ (P8 (flip c) - P8 c)) ∈ L := by
  have h1 := L.lie_mem (I_Sym8_kron_F8_mem hL h) (one_kron_R_mem hL c (flip c) (flip_ne c).symm)
  rw [smul_lie, lie_kron_left_one, lie_F8_R_flip, Matrix.kronecker_smul, smul_comm Complex.I] at h1
  exact mem_of_two_smul h1

theorem I_Sym8_kron_Sym8_mem {a b : Fin 8} (h : sgn a ≠ sgn b) {c d : Fin 8} (hcd : c ≠ d) :
    Complex.I • (Sym8 a b ⊗ₖ Sym8 c d) ∈ L := by
  have h1 := I_Sym8_kron_PPflip_mem hL h (flip c)
  rw [flip_flip] at h1
  have h2 := L.lie_mem h1 (one_kron_R_mem hL c d hcd)
  rw [smul_lie, lie_kron_left_one] at h2
  by_cases hd : d = flip c
  · subst hd
    rw [lie_PP_R_same (flip_ne c).symm, Matrix.kronecker_smul, smul_comm Complex.I] at h2
    exact mem_of_two_smul h2
  · rwa [lie_PP_R (flip_ne c).symm hcd (Ne.symm hd)] at h2

theorem I_Sym8_kron_PP_mem {a b : Fin 8} (h : sgn a ≠ sgn b) {c d : Fin 8} (hcd : c ≠ d) :
    Complex.I • (Sym8 a b ⊗ₖ (P8 d - P8 c)) ∈ L := by
  have h2 := L.lie_mem (I_Sym8_kron_Sym8_mem hL h hcd) (one_kron_R_mem hL c d hcd)
  rw [smul_lie, lie_kron_left_one, lie_Sym8_R hcd, Matrix.kronecker_smul, smul_comm Complex.I] at h2
  exact mem_of_two_smul h2

theorem I_PPflip_kron_Sym8_mem {c d : Fin 8} (h : sgn c ≠ sgn d) (a : Fin 8) :
    Complex.I • ((P8 (flip a) - P8 a) ⊗ₖ Sym8 c d) ∈ L := by
  have h1 := L.lie_mem (I_F8_kron_Sym8_mem hL h) (R_kron_one_mem hL a (flip a) (flip_ne a).symm)
  rw [smul_lie, lie_kron_right_one, lie_F8_R_flip, Matrix.smul_kronecker, smul_comm Complex.I] at h1
  exact mem_of_two_smul h1

theorem I_Sym8_kron_Sym8_mem' {c d : Fin 8} (h : sgn c ≠ sgn d) {a b : Fin 8} (hab : a ≠ b) :
    Complex.I • (Sym8 a b ⊗ₖ Sym8 c d) ∈ L := by
  have h1 := I_PPflip_kron_Sym8_mem hL h (flip a)
  rw [flip_flip] at h1
  have h2 := L.lie_mem h1 (R_kron_one_mem hL a b hab)
  rw [smul_lie, lie_kron_right_one] at h2
  by_cases hb : b = flip a
  · subst hb
    rw [lie_PP_R_same (flip_ne a).symm, Matrix.smul_kronecker, smul_comm Complex.I] at h2
    exact mem_of_two_smul h2
  · rwa [lie_PP_R (flip_ne a).symm hab (Ne.symm hb)] at h2

theorem I_PP_kron_Sym8_mem {c d : Fin 8} (h : sgn c ≠ sgn d) {a b : Fin 8} (hab : a ≠ b) :
    Complex.I • ((P8 a - P8 b) ⊗ₖ Sym8 c d) ∈ L := by
  have h2 := L.lie_mem (I_Sym8_kron_Sym8_mem' hL h hab) (R_kron_one_mem hL a b hab)
  rw [smul_lie, lie_kron_right_one, lie_Sym8_R hab, Matrix.smul_kronecker, smul_comm Complex.I] at h2
  have h3 := mem_of_two_smul h2
  have e : Complex.I • ((P8 a - P8 b) ⊗ₖ Sym8 c d) =
      -(Complex.I • ((P8 b - P8 a) ⊗ₖ Sym8 c d)) := by
    rw [← smul_neg, ← neg_kron, neg_sub]
  rw [e]
  exact L.neg_mem h3

theorem R_kron_Sym8_mem {a b : Fin 8} (h : sgn a ≠ sgn b) {d e : Fin 8} (hde : d ≠ e) :
    R a b ⊗ₖ Sym8 d e ∈ L := by
  obtain ⟨c, hce, hcd, hcs⟩ := exists_opp_sign e d
  have hab := ne_of_sgn_ne h
  have h1 := I_Sym8_kron_Sym8_mem hL h hcd
  have h2 := I_PP_kron_Sym8_mem hL hcs hab
  have h3 := L.lie_mem h1 h2
  rw [smul_lie, lie_smul, smul_smul, Complex.I_mul_I, lie_kron, Sym8_mul_PP hab, PP_mul_Sym8 hab,
    Sym8_mul_Sym8 hcd hce hde, Sym8_mul_Sym8 hce hcd (Ne.symm hde), neg_kron] at h3
  have e : (-1 : ℂ) • (-(R a b ⊗ₖ single d e (1 : ℂ)) - R a b ⊗ₖ single e d 1) =
      R a b ⊗ₖ Sym8 d e := by
    rw [neg_one_smul, Sym8, Matrix.kronecker_add]; abel
  rwa [e] at h3

theorem R_kron_PP_mem {a b : Fin 8} (h : sgn a ≠ sgn b) {d e : Fin 8} (hde : d ≠ e) :
    R a b ⊗ₖ (P8 e - P8 d) ∈ L := by
  have h1 := L.lie_mem (R_kron_Sym8_mem hL h hde) (one_kron_R_mem hL d e hde)
  rw [lie_kron_left_one, lie_Sym8_R hde, Matrix.kronecker_smul] at h1
  exact mem_of_two_smul h1

theorem R_kron_P8_mem_ne {a b : Fin 8} (h : sgn a ≠ sgn b) (d : Fin 8) :
    R a b ⊗ₖ P8 d ∈ L := by
  have hab := ne_of_sgn_ne h
  have hsum : ∑ e : Fin 8, R a b ⊗ₖ (P8 e - P8 d) ∈ L := by
    refine Submodule.sum_mem _ fun e _ => ?_
    by_cases he : e = d
    · subst he; rw [sub_self, Matrix.kronecker_zero]; exact L.zero_mem
    · exact R_kron_PP_mem hL h (fun h' => he h'.symm)
  have h1 := L.sub_mem (R_kron_one_mem hL a b hab) hsum
  rw [← kron_sum, sum_PP, kron_sub, Matrix.kronecker_smul, sub_sub_cancel] at h1
  exact mem_of_eight_smul h1

theorem R_kron_P8_mem {a b : Fin 8} (hab : a ≠ b) (d : Fin 8) : R a b ⊗ₖ P8 d ∈ L := by
  by_cases hs : sgn a = sgn b
  · obtain ⟨k, hka, hkb, hks⟩ := exists_opp_sign a b
    have h1 := R_kron_P8_mem_ne hL (Ne.symm hks) d
    have h2 := R_kron_P8_mem_ne hL (hs ▸ hks) d
    have h3 := L.lie_mem h1 h2
    rwa [lie_kron, P8_mul_P8, ← sub_kron, ← Ring.lie_def, lie_R_R (Ne.symm hka) hkb hab] at h3
  · exact R_kron_P8_mem_ne hL hs d

omit hL in
theorem pair_ne_left {a b c d : Fin 8} (h : a ≠ b) : ((a, c) : Fin 8 × Fin 8) ≠ (b, d) :=
  fun e => h (Prod.mk.inj e).1

omit hL in
theorem pair_ne_right {a b c d : Fin 8} (h : c ≠ d) : ((a, c) : Fin 8 × Fin 8) ≠ (b, d) :=
  fun e => h (Prod.mk.inj e).2

theorem I'_col_mem {b e : Fin 8} (hbe : b ≠ e) (c : Fin 8) :
    I' ((b, c) : Fin 8 × Fin 8) (e, c) ∈ L := by
  obtain ⟨a, hab, hae, has⟩ := exists_opp_sign b e
  have h1 := I_Sym8_kron_PP_mem hL has (flip_ne c)
  rw [I_Sym8_kron_PP] at h1
  have h2 := R_kron_P8_mem hL hab c
  rw [R_kron_P8] at h2
  have h3 := L.lie_mem h2 h1
  rw [lie_sub, lie_R_I'_same (pair_ne_left hab),
    lie_R_I'_disjoint (pair_ne_right (flip_ne c).symm) (pair_ne_left hab)
      (pair_ne_left (Ne.symm hab)) (pair_ne_right (flip_ne c).symm), sub_zero] at h3
  have h4 := L.smul_mem (1 / 2 : ℝ) h3
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h4
  have h5' : R ((b, c) : Fin 8 × Fin 8) (e, c) ∈ L := by
    rw [← R_kron_P8]; exact R_kron_P8_mem hL hbe c
  have h5 := L.lie_mem h5' h4
  rwa [lie_R_D (pair_ne_left hab) (pair_ne_left hbe) (pair_ne_left hae)] at h5

theorem R_cross_mem {a e : Fin 8} (hae : a ≠ e) {c d : Fin 8} (hcd : c ≠ d) :
    R ((a, c) : Fin 8 × Fin 8) (e, d) ∈ L := by
  obtain ⟨b, hba, hbe, hbs⟩ := exists_opp_sign a e
  have h1 := I_Sym8_kron_Sym8_mem hL (Ne.symm hbs) hcd
  rw [I_Sym8_kron_Sym8] at h1
  have h2 := I'_col_mem hL hbe d
  have h3 := L.lie_mem h1 h2
  rw [add_lie, lie_I'_I' (pair_ne_left (Ne.symm hba)) (pair_ne_left hbe) (pair_ne_left hae),
    lie_I'_I'_disjoint (pair_ne_left (Ne.symm hba)) (pair_ne_left hae)
      (pair_ne_right hcd) (pair_ne_left hbe), add_zero] at h3
  have := L.neg_mem h3
  rwa [neg_neg] at this

def adj (u v : Fin 8 × Fin 8) : Prop := u ≠ v ∧ (u.2 = v.2 ∨ u.1 ≠ v.1)

omit hL in
theorem adj_irrefl (u : Fin 8 × Fin 8) : ¬ adj u u := fun h => h.1 rfl

theorem adj_R_mem : ∀ u v, adj u v → R u v ∈ L := by
  rintro ⟨a, c⟩ ⟨b, d⟩ ⟨hne, h⟩
  rcases h with h | h
  · simp only at h; subst h
    have hab : a ≠ b := fun e => hne (by rw [e])
    rw [← R_kron_P8]; exact R_kron_P8_mem hL hab c
  · simp only at h
    by_cases hcd : c = d
    · subst hcd; rw [← R_kron_P8]; exact R_kron_P8_mem hL h c
    · exact R_cross_mem hL h hcd

omit hL in
theorem adj_connected : ∀ u v : Fin 8 × Fin 8, u ≠ v → Relation.TransGen adj u v := by
  rintro ⟨a, c⟩ ⟨b, d⟩ hne
  by_cases hab : a = b
  · subst hab
    have hcd : c ≠ d := fun e => hne (by rw [e])
    have h1 : adj (a, c) (flip a, c) := ⟨pair_ne_left (flip_ne a).symm, Or.inl rfl⟩
    have h2 : adj (flip a, c) (a, d) := ⟨pair_ne_left (flip_ne a), Or.inr (flip_ne a)⟩
    exact Relation.TransGen.tail (Relation.TransGen.single h1) h2
  · exact Relation.TransGen.single ⟨hne, Or.inr hab⟩

theorem su_le_of_isClosed : (su : LieSubalgebra ℝ M64) ≤ L :=
  su_le_of_connected_R L adj adj_irrefl (adj_R_mem hL) adj_connected
    (pair_ne_left (show (0 : Fin 8) ≠ 1 by decide))
    (I'_col_mem hL (show (0 : Fin 8) ≠ 1 by decide) 0)

end chain

theorem ad_mem_su (X : M64) (hX : X * X = 1) (hXh : Xᴴ = X) {Y : M64}
    (hY : Y ∈ (su : LieSubalgebra ℝ M64)) : ad X Y ∈ (su : LieSubalgebra ℝ M64) := by
  obtain ⟨hs, ht⟩ := (mem_su).1 hY
  refine ⟨?_, ?_⟩
  · simp only [ad, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hs, hXh, Complex.star_def, map_div₀, Complex.conj_I,
      Complex.conj_ofNat, map_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_eq_mul, Matrix.mul_assoc]
    ring
  · simp only [ad, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, ht]
    rw [Matrix.trace_mul_comm X Y, Matrix.trace_mul_comm (X * Y) X, ← mul_assoc, hX, one_mul, ht]
    simp

theorem su_isClosed : IsClosed (su : LieSubalgebra ℝ M64) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hjk hik
    have hc := cyc_conjTranspose i j k hij hjk hik
    have htr := cyc_trace i j k hij hjk hik
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Matrix.conjTranspose_kronecker, hc, Matrix.conjTranspose_one, neg_kron]
    · rw [Matrix.trace_kronecker, htr, zero_mul]
    · rw [Matrix.conjTranspose_kronecker, hc, Matrix.conjTranspose_one, kron_neg]
    · rw [Matrix.trace_kronecker, htr, mul_zero]
  · intro Y hY; exact ad_mem_su X12 X12_mul_X12 X12_conjTranspose hY
  · intro Y hY; exact ad_mem_su X21 X21_mul_X21 X21_conjTranspose hY

theorem twoChannelAlgebra_eq_su : twoChannelAlgebra = (su : LieSubalgebra ℝ M64) := by
  apply le_antisymm
  · exact sInf_le su_isClosed
  · exact le_sInf fun L hL => su_le_of_isClosed hL

theorem mem_twoChannelAlgebra_iff (Y : M64) :
    Y ∈ twoChannelAlgebra ↔ Yᴴ = -Y ∧ Y.trace = 0 := by
  rw [twoChannelAlgebra_eq_su]; exact mem_su

end

end TwoChannelLieClosure
end Quantum
end RecognitionPhysics.Derivation
