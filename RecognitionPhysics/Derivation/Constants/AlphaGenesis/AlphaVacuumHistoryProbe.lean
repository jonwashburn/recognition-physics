import RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaVacuumHistoryProbe

open RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel
noncomputable section

def pathAdj (b : ℝ) (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then b
  else 0

theorem pathAdj_nonneg (b : ℝ) (hb : 0 ≤ b) (i j : Fin 4) :
    0 ≤ pathAdj b i j := by
  fin_cases i <;> fin_cases j <;> simp [pathAdj, hb]

theorem pathAdj_symm (b : ℝ) (i j : Fin 4) :
    pathAdj b i j = pathAdj b j i := by
  fin_cases i <;> fin_cases j <;> simp [pathAdj]

theorem pathAdj_diag_zero (b : ℝ) (i : Fin 4) : pathAdj b i i = 0 := by
  fin_cases i <;> simp [pathAdj]

def pathData (b : ℝ) (hb : 0 ≤ b) : Data (S := Fin 4) where
  adj := pathAdj b
  g := fun _ => 1
  w := fun i => 1 + ∑ j : Fin 4, pathAdj b i j
  adj_nonneg := pathAdj_nonneg b hb
  adj_symm := pathAdj_symm b
  adj_diag_zero := pathAdj_diag_zero b
  g_pos := by intro i; norm_num
  w_pos := by
    intro i
    have h := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => pathAdj_nonneg b hb i j)
    linarith
  balance := by
    intro i
    simp

def fourExcursion (d : Data (S := Fin 4)) : ℝ :=
  transition d 0 1 * transition d 1 2 *
    transition d 2 1 * transition d 1 0

theorem pathData_local_rates (b : ℝ) (hb : 0 ≤ b) :
    transition (pathData b hb) 0 0 = 1 / 2 ∧
    transition (pathData b hb) 0 1 = 1 / 2 ∧
    transition (pathData b hb) 1 0 = 1 / 3 ∧
    transition (pathData b hb) 1 2 = 1 / 3 := by
  simp [transition, augmented, identity, pathData, pathAdj,
    Fin.sum_univ_four] <;> norm_num <;> ring

theorem pathData_deep_rate (b : ℝ) (hb : 0 ≤ b) :
    transition (pathData b hb) 2 1 = 1 / (2 + b) := by
  simp [transition, augmented, identity, pathData, pathAdj,
    Fin.sum_univ_four] <;> norm_num <;> ring

theorem same_immediate_return_different_four_history :
    transition (pathData 0 (by norm_num)) 0 1 *
        transition (pathData 0 (by norm_num)) 1 0 =
      transition (pathData 1 (by norm_num)) 0 1 *
        transition (pathData 1 (by norm_num)) 1 0 ∧
    fourExcursion (pathData 0 (by norm_num)) ≠
      fourExcursion (pathData 1 (by norm_num)) := by
  obtain ⟨_, outZero, backZero, viaZero⟩ := pathData_local_rates 0 (by norm_num)
  obtain ⟨_, outOne, backOne, viaOne⟩ := pathData_local_rates 1 (by norm_num)
  have d0 := pathData_deep_rate 0 (by norm_num)
  have d1 := pathData_deep_rate 1 (by norm_num)
  constructor
  · rw [outZero, backZero, outOne, backOne]
  · intro heq
    unfold fourExcursion at heq
    rw [outZero, viaZero, d0, backZero,
      outOne, viaOne, d1, backOne] at heq
    norm_num at heq

theorem concrete_two_and_four_history_rates :
    transition (pathData 0 (by norm_num)) 0 1 *
        transition (pathData 0 (by norm_num)) 1 0 = 1 / 6 ∧
    transition (pathData 1 (by norm_num)) 0 1 *
        transition (pathData 1 (by norm_num)) 1 0 = 1 / 6 ∧
    fourExcursion (pathData 0 (by norm_num)) = 1 / 36 ∧
    fourExcursion (pathData 1 (by norm_num)) = 1 / 54 := by
  obtain ⟨_, outZero, backZero, viaZero⟩ := pathData_local_rates 0 (by norm_num)
  obtain ⟨_, outOne, backOne, viaOne⟩ := pathData_local_rates 1 (by norm_num)
  have d0 := pathData_deep_rate 0 (by norm_num)
  have d1 := pathData_deep_rate 1 (by norm_num)
  constructor
  · rw [outZero, backZero]; norm_num
  constructor
  · rw [outOne, backOne]; norm_num
  constructor
  · unfold fourExcursion
    rw [outZero, viaZero, d0, backZero]
    norm_num
  · unfold fourExcursion
    rw [outOne, viaOne, d1, backOne]
    norm_num

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaVacuumHistoryProbe
