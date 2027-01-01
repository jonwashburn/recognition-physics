import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix

variable {n : ℕ}

theorem commute_diag_distinct (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) (ha : Function.Injective a)
    (h : M * Matrix.diagonal a = Matrix.diagonal a * M) (i j : Fin n) (hij : i ≠ j) : M i j = 0 := by
  have e := congrFun (congrFun h i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (fun h' => hij (ha h').symm)
  have : M i j * (a j - a i) = 0 := by rw [mul_sub]; linear_combination e
  exact (mul_eq_zero.mp this).resolve_right hne

theorem commute_full_equal (M d : Matrix (Fin n) (Fin n) ℂ) (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hd : ∀ i j, d i j ≠ 0) (h : M * d = d * M) (i j : Fin n) : M i i = M j j := by
  have e := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply] at e
  have e1 : ∑ k, M i k * d k j = M i i * d i j := by
    rw [Finset.sum_eq_single i]
    · intro k _ hk; rw [hdiag i k (Ne.symm hk), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  have e2 : ∑ k, d i k * M k j = d i j * M j j := by
    rw [Finset.sum_eq_single j]
    · intro k _ hk; rw [hdiag k j hk, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  rw [e1, e2] at e
  have : d i j * (M i i - M j j) = 0 := by linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hd i j))

theorem no_split_of_two_turns (M d : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℂ) (ha : Function.Injective a)
    (hd : ∀ i j, d i j ≠ 0) (h1 : M * Matrix.diagonal a = Matrix.diagonal a * M) (h2 : M * d = d * M) (i₀ : Fin n) :
    M = M i₀ i₀ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hdiag := commute_diag_distinct M a ha h1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [commute_full_equal M d hdiag hd h2 i i₀]
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

theorem sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

theorem sqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

noncomputable def halfZ : Fin 2 → ℂ := ![(1 - Complex.I) / Real.sqrt 2, (1 + Complex.I) / Real.sqrt 2]

noncomputable def halfY : Matrix (Fin 2) (Fin 2) ℂ := !![1 / Real.sqrt 2, -1 / Real.sqrt 2; 1 / Real.sqrt 2, 1 / Real.sqrt 2]

theorem halfZ_inj : Function.Injective halfZ := by
  have h2 := sqrt2_ne
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [halfZ] at h ⊢ <;>
  · field_simp at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    linarith

theorem half_no_split (M : Matrix (Fin 2) (Fin 2) ℂ) (h1 : M * Matrix.diagonal halfZ = Matrix.diagonal halfZ * M)
    (h2 : M * halfY = halfY * M) : M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine no_split_of_two_turns M halfY halfZ halfZ_inj ?_ h1 h2 0
  have h := sqrt2_ne
  intro i j
  fin_cases i <;> fin_cases j <;> simp [halfY, h]

noncomputable def threeZ : Fin 4 → ℂ :=
  ![(-1 - Complex.I) / Real.sqrt 2, (1 - Complex.I) / Real.sqrt 2, (1 + Complex.I) / Real.sqrt 2,
    (-1 + Complex.I) / Real.sqrt 2]

noncomputable def threeY : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / (2 * (Real.sqrt 2 : ℂ))) • !![(1 : ℂ), -(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ), -1;
    (Real.sqrt 3 : ℂ), -1, -1, (Real.sqrt 3 : ℂ);
    (Real.sqrt 3 : ℂ), 1, -1, -(Real.sqrt 3 : ℂ);
    1, (Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ), 1]

theorem threeZ_inj : Function.Injective threeZ := by
  have h2 := sqrt2_ne
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [threeZ] at h ⊢ <;>
  · field_simp at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    linarith

theorem three_halves_no_split (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h1 : M * Matrix.diagonal threeZ = Matrix.diagonal threeZ * M) (h2 : M * threeY = threeY * M) :
    M = M 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  refine no_split_of_two_turns M threeY threeZ threeZ_inj ?_ h1 h2 0
  have h2' := sqrt2_ne
  have h3 := sqrt3_ne
  intro i j
  fin_cases i <;> fin_cases j <;> simp [threeY, h2', h3]

end RecognitionPhysics.Derivation.Foundation.TurningKept
