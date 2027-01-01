import RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMomentumMeasure

open MeasureTheory
open NativePhotonDispersion
open scoped ENNReal

noncomputable section

def angleMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioc (-Real.pi) Real.pi)

theorem angleMeasure_eq : angleMeasure =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi) := by
  simp only [angleMeasure, ProbabilityTheory.cond, Real.volume_Ioc,
    sub_neg_eq_add, ← two_mul]

theorem angleMeasure_probability : IsProbabilityMeasure angleMeasure := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

instance : IsProbabilityMeasure angleMeasure := angleMeasure_probability

def momentumMeasure : Measure Momentum :=
  Measure.pi (fun _ : Fin 3 => angleMeasure)

instance : IsProbabilityMeasure momentumMeasure := by
  unfold momentumMeasure
  infer_instance

theorem momentumMeasure_univ : momentumMeasure Set.univ = 1 :=
  measure_univ

theorem angleMeasure_ae_mem :
    ∀ᵐ x ∂angleMeasure, x ∈ Set.Ioc (-Real.pi) Real.pi :=
  ProbabilityTheory.ae_cond_mem measurableSet_Ioc

theorem angleMeasure_ae_ne_zero : ∀ᵐ x ∂angleMeasure, x ≠ 0 :=
  ProbabilityTheory.cond_absolutelyContinuous.ae_le
    ((volume : Measure ℝ).ae_ne 0)

theorem frequency_ae_pos {CE : ℝ} (hCE : 0 < CE) :
    ∀ᵐ k ∂momentumMeasure, 0 < frequency CE k := by
  have hm : ∀ᵐ k ∂momentumMeasure,
      k 0 ∈ Set.Ioc (-Real.pi) Real.pi :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => angleMeasure)
      (i := 0)) angleMeasure_ae_mem
  have hn : ∀ᵐ k ∂momentumMeasure, k 0 ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => angleMeasure)
      (i := 0)) angleMeasure_ae_ne_zero
  filter_upwards [hm, hn] with k hk hne
  have hc : Real.cos (k 0) < 1 := by
    apply lt_of_le_of_ne (Real.cos_le_one _)
    intro heq
    exact hne ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [hk.1, Real.pi_pos])
      (by linarith [hk.2, Real.pi_pos])).mp heq)
  have hs : 1 - Real.cos (k 0) ≤ ∑ j : Fin 3, (1 - Real.cos (k j)) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (Real.cos_le_one _))
      (Finset.mem_univ 0)
  have hSymbol : 0 < latticeSymbol k := by
    unfold latticeSymbol
    linarith
  unfold frequency
  exact mul_pos (mul_pos (by norm_num) hCE)
    (Real.arsinh_pos_iff.mpr (div_pos (Real.sqrt_pos.mpr hSymbol) (by norm_num)))

def sectorMeasure (n : ℕ) : Measure (Fin n → Momentum) :=
  Measure.pi (fun _ : Fin n => momentumMeasure)

instance (n : ℕ) : IsProbabilityMeasure (sectorMeasure n) := by
  unfold sectorMeasure
  infer_instance

theorem sectorMeasure_univ (n : ℕ) : sectorMeasure n Set.univ = 1 :=
  measure_univ

theorem sectorEnergy_succ_ae_pos {CE : ℝ} (hCE : 0 < CE) (n : ℕ) :
    ∀ᵐ k ∂sectorMeasure (n + 1), 0 < sectorEnergy CE (n + 1) k := by
  have hfirst : ∀ᵐ k ∂sectorMeasure (n + 1), 0 < frequency CE (k 0) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => momentumMeasure)
      (i := 0)) (frequency_ae_pos hCE)
  filter_upwards [hfirst] with k hk
  apply lt_of_lt_of_le hk
  exact Finset.single_le_sum (fun j _ => frequency_nonneg hCE.le (k j))
    (Finset.mem_univ 0)

theorem sectorRelabel_preserves (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Momentum) σ)
      (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => momentumMeasure) σ

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonMomentumMeasure
