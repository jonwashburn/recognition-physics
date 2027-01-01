import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

abbrev Momentum := Fin 3 → ℝ

def latticeSymbol (k : Momentum) : ℝ :=
  2 * ∑ j, (1 - Real.cos (k j))

def frequency (CE : ℝ) (k : Momentum) : ℝ :=
  2 * CE * Real.arsinh (Real.sqrt (latticeSymbol k) / 2)

def band (CE : ℝ) : ℝ := 2 * CE * Real.arsinh (Real.sqrt 3)

theorem latticeSymbol_nonneg (k : Momentum) : 0 ≤ latticeSymbol k := by
  unfold latticeSymbol
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Real.cos_le_one _)

theorem latticeSymbol_le_twelve (k : Momentum) : latticeSymbol k ≤ 12 := by
  have hs : (∑ j : Fin 3, (1 - Real.cos (k j))) ≤ ∑ _j : Fin 3, (2 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    linarith [Real.neg_one_le_cos (k j)]
  calc
    latticeSymbol k ≤ 2 * (∑ _j : Fin 3, (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 12 := by norm_num

theorem latticeSymbol_continuous : Continuous latticeSymbol := by
  unfold latticeSymbol
  fun_prop

theorem frequency_continuous (CE : ℝ) : Continuous (frequency CE) := by
  unfold frequency
  exact (continuous_const.mul continuous_const).mul
    (Real.continuous_arsinh.comp
      ((Real.continuous_sqrt.comp latticeSymbol_continuous).div_const 2))

theorem frequency_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (k : Momentum) :
    0 ≤ frequency CE k := by
  unfold frequency
  exact mul_nonneg (mul_nonneg (by norm_num) hCE)
    (Real.arsinh_nonneg_iff.mpr (div_nonneg (Real.sqrt_nonneg _) (by norm_num)))

theorem band_nonneg {CE : ℝ} (hCE : 0 ≤ CE) : 0 ≤ band CE := by
  unfold band
  exact mul_nonneg (mul_nonneg (by norm_num) hCE)
    (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _))

theorem frequency_le_band {CE : ℝ} (hCE : 0 ≤ CE) (k : Momentum) :
    frequency CE k ≤ band CE := by
  have hs : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hroot := Real.sqrt_le_sqrt (latticeSymbol_le_twelve k)
  rw [hs] at hroot
  have hh : Real.sqrt (latticeSymbol k) / 2 ≤ Real.sqrt 3 := by linarith
  exact mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr hh)
    (mul_nonneg (by norm_num) hCE)

theorem frequency_zero (CE : ℝ) : frequency CE (fun _ => 0) = 0 := by
  simp [frequency, latticeSymbol]

def sectorEnergy (CE : ℝ) (n : ℕ) (k : Fin n → Momentum) : ℝ :=
  ∑ i, frequency CE (k i)

theorem sectorEnergy_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (k : Fin n → Momentum) : 0 ≤ sectorEnergy CE n k :=
  Finset.sum_nonneg fun i _ => frequency_nonneg hCE (k i)

theorem sectorEnergy_le {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (k : Fin n → Momentum) : sectorEnergy CE n k ≤ n * band CE := by
  calc
    sectorEnergy CE n k ≤ ∑ _i : Fin n, band CE :=
      Finset.sum_le_sum fun i _ => frequency_le_band hCE (k i)
    _ = n * band CE := by simp

theorem sectorEnergy_continuous (CE : ℝ) (n : ℕ) :
    Continuous (sectorEnergy CE n) := by
  unfold sectorEnergy
  exact continuous_finset_sum _ fun i _ =>
    (frequency_continuous CE).comp (continuous_apply i)

theorem sectorEnergy_permute (CE : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin n → Momentum) :
    sectorEnergy CE n (k ∘ σ) = sectorEnergy CE n k := by
  unfold sectorEnergy
  exact Equiv.sum_comp σ (fun i => frequency CE (k i))

theorem sectorEnergy_memLp_top {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (μ : Measure (Fin n → Momentum)) : MemLp (sectorEnergy CE n) ∞ μ := by
  apply memLp_top_of_bound
    (sectorEnergy_continuous CE n).aestronglyMeasurable (n * band CE)
  exact Filter.Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sectorEnergy_nonneg hCE n k)]
    exact sectorEnergy_le hCE n k

def sectorWeight {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (μ : Measure (Fin n → Momentum)) : Lp ℝ ∞ μ :=
  (sectorEnergy_memLp_top hCE n μ).toLp (sectorEnergy CE n)

theorem sectorWeight_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (μ : Measure (Fin n → Momentum)) :
    sectorWeight hCE n μ =ᵐ[μ] sectorEnergy CE n :=
  (sectorEnergy_memLp_top hCE n μ).coeFn_toLp

theorem sectorWeight_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (μ : Measure (Fin n → Momentum)) :
    ∀ᵐ k ∂μ, 0 ≤ sectorWeight hCE n μ k := by
  filter_upwards [sectorWeight_ae hCE n μ] with k hk
  rw [hk]
  exact sectorEnergy_nonneg hCE n k

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion
