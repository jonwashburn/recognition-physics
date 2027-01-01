import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonUnitaryProductLimit
open Filter NormedSpace
open scoped Topology

section Contractions
variable {D : Type*} [NormedRing D] [NormOneClass D]

theorem contraction_power_error (a b : D) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ‖b ^ n‖ ≤ 1 := (norm_pow_le b n).trans (by simpa using pow_le_pow_left₀ (norm_nonneg b) hb n)
    have he : a ^ (n+1) - b ^ (n+1) = (a ^ n - b ^ n)*a + b ^ n*(a-b) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(a ^ n - b ^ n)*a‖ + ‖b ^ n*(a-b)‖ := norm_add_le _ _
      _ ≤ ‖a ^ n - b ^ n‖*‖a‖ + ‖b ^ n‖*‖a-b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((n:ℝ)*‖a-b‖)*1 + 1*‖a-b‖ := by gcongr
      _ = ((n+1:ℕ):ℝ)*‖a-b‖ := by push_cast; ring

variable [NormedAlgebra ℝ D]

theorem contraction_curves_same_limit (f g : ℝ → D) (X : D)
    (h0 : f 0 = g 0) (hf : HasDerivAt f X 0) (hg : HasDerivAt g X 0)
    (hfC : ∀ s, ‖f s‖ ≤ 1) (hgC : ∀ s, ‖g s‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖f (t/(n+1)) ^ (n+1) - g (t/(n+1)) ^ (n+1)‖)
      atTop (𝓝 0) := by
  have hsmall : (fun s => f s - g s) =o[𝓝 (0:ℝ)] (fun s => s) := by
    simpa [h0] using (hasDerivAt_iff_isLittleO.mp (hf.sub hg))
  have ht : Tendsto (fun n : ℕ => t/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hc : 0 < ε / (2*(|t|+1)) := by positivity
  have he := ht.eventually (hsmall.def hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun n hn => ?_⟩
  have hnpos : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hlocal := hN n hn
  have hbound := contraction_power_error (f (t/((n:ℝ)+1))) (g (t/((n:ℝ)+1)))
    (hfC _) (hgC _) (n+1)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hnpos] at hlocal
  have heq : ((n:ℝ)+1) * (ε / (2*(|t|+1)) * (|t|/((n:ℝ)+1))) =
      (ε / (2*(|t|+1))) * |t| := by field_simp
  have hb : ‖f (t/((n:ℝ)+1)) ^ (n+1) - g (t/((n:ℝ)+1)) ^ (n+1)‖ ≤
      (ε / (2*(|t|+1))) * |t| := by
    calc
      _ ≤ ((n:ℝ)+1) * ‖f (t/((n:ℝ)+1))-g (t/((n:ℝ)+1))‖ := by simpa using hbound
      _ ≤ ((n:ℝ)+1) * (ε / (2*(|t|+1)) * (|t|/((n:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hlocal hnpos.le
      _ = _ := heq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  apply hb.trans_lt
  have hd : 0 < 2*(|t|+1) := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
  nlinarith [abs_nonneg t]

end Contractions

section Exponentials
variable {D : Type*} [NormedRing D] [NormOneClass D] [NormedAlgebra ℝ D] [CompleteSpace D]

theorem exponential_step_power (X : D) (t : ℝ) (n : ℕ) :
    exp ℝ ((t/((n:ℝ)+1)) • X) ^ (n+1) = exp ℝ (t • X) := by
  rw [← exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp

theorem exponential_product_limit (X Y : D)
    (hX : ∀ s : ℝ, ‖exp ℝ (s • X)‖ ≤ 1)
    (hY : ∀ s : ℝ, ‖exp ℝ (s • Y)‖ ≤ 1)
    (hXY : ∀ s : ℝ, ‖exp ℝ (s • (X+Y))‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ℝ ((t/((n:ℝ)+1)) • X) *
      exp ℝ ((t/((n:ℝ)+1)) • Y)) ^ (n+1)) atTop (𝓝 (exp ℝ (t • (X+Y)))) := by
  have hf : HasDerivAt (fun s : ℝ => exp ℝ (s • X)*exp ℝ (s • Y)) (X+Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0:ℝ)).mul (hasDerivAt_exp_smul_const Y (0:ℝ))
  have hg : HasDerivAt (fun s : ℝ => exp ℝ (s • (X+Y))) (X+Y) 0 := by
    simpa using hasDerivAt_exp_smul_const (X+Y) (0:ℝ)
  have hfC : ∀ s : ℝ, ‖exp ℝ (s • X)*exp ℝ (s • Y)‖ ≤ 1 := by
    intro s
    exact (norm_mul_le _ _).trans (by nlinarith [hX s,hY s,norm_nonneg (exp ℝ (s • X)),norm_nonneg (exp ℝ (s • Y))])
  have h := contraction_curves_same_limit _ _ (X+Y) (by simp) hf hg hfC hXY t
  simp only [exponential_step_power] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

end Exponentials

section SkewAdjoint
variable {D : Type*} [CStarAlgebra D] [Nontrivial D]

theorem skew_exponential_norm {X : D} (hX : X ∈ skewAdjoint D) (s : ℝ) :
    ‖exp ℝ (s • X)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint ℝ (skewAdjoint.smul_mem s hX))

theorem skew_exponential_product_limit {X Y : D}
    (hX : X ∈ skewAdjoint D) (hY : Y ∈ skewAdjoint D) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ℝ ((t/((n:ℝ)+1)) • X) *
      exp ℝ ((t/((n:ℝ)+1)) • Y)) ^ (n+1)) atTop (𝓝 (exp ℝ (t • (X+Y)))) :=
  exponential_product_limit X Y (fun s => (skew_exponential_norm hX s).le)
    (fun s => (skew_exponential_norm hY s).le)
    (fun s => (skew_exponential_norm (add_mem hX hY) s).le) t

end SkewAdjoint
end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonUnitaryProductLimit
