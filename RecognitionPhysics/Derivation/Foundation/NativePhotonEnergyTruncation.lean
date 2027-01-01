import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSectorCompactness
import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyTruncation

open Filter NativePhotonPhysicalField NativePhotonGraphCore
open NativePhotonFiniteSectorCompactness NativePhotonAnnihilationEnergy
open scoped BigOperators Topology InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem truncate_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) : truncate R ψ ∈ (freeEnergy hCE).domain := by
  rw [← truncateDomain_coe (energy hCE) R ψ]
  exact (truncateDomain (energy hCE) R ψ).property

theorem truncate_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) : HasFiniteEnergy hCE (truncate R ψ) := by
  exact freeEnergy_hasFiniteEnergy hCE
    ⟨truncate R ψ, truncate_mem_freeEnergy hCE R ψ⟩

theorem truncate_energyMoment {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) :
    energyMoment hCE (truncate R ψ) =
      ∑ n ∈ Finset.range R, (inner ℂ (ψ n) (energy hCE n (ψ n))).re := by
  classical
  unfold energyMoment
  rw [tsum_eq_sum (s := Finset.range R) (fun n hn => ?_)]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [truncate_apply, if_pos (Finset.mem_range.mp hn)]
  · have hn' : ¬n < R := by simpa only [Finset.mem_range] using hn
    simp only [truncate_apply, if_neg hn', map_zero, inner_zero_left, Complex.zero_re]

theorem truncate_energyMoment_le {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    energyMoment hCE (truncate R ψ) ≤ energyMoment hCE ψ := by
  rw [truncate_energyMoment]
  exact Summable.sum_le_tsum (Finset.range R)
    (fun n _ => energy_nonneg hCE n (ψ n)) hψ

theorem truncate_energyMoment_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    Tendsto (fun R => energyMoment hCE (truncate R ψ)) atTop
      (𝓝 (energyMoment hCE ψ)) := by
  simpa only [truncate_energyMoment] using hψ.hasSum.tendsto_sum_nat

theorem sub_truncate_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasFiniteEnergy hCE (ψ - truncate R ψ) := by
  apply Summable.of_nonneg_of_le
    (fun n => energy_nonneg hCE n ((ψ - truncate R ψ) n)) ?_ hψ
  intro n
  by_cases hn : n < R
  · simpa only [lp.coeFn_sub, Pi.sub_apply, truncate_apply, if_pos hn,
      sub_self, map_zero, inner_zero_left, Complex.zero_re] using
      energy_nonneg hCE n (ψ n)
  · simp only [lp.coeFn_sub, Pi.sub_apply, truncate_apply, if_neg hn, sub_zero, le_refl]

theorem truncate_add_tail_energyMoment {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    energyMoment hCE (truncate R ψ) +
      energyMoment hCE (ψ - truncate R ψ) = energyMoment hCE ψ := by
  have hh := truncate_hasFiniteEnergy hCE R ψ
  have ht := sub_truncate_hasFiniteEnergy hCE R ψ hψ
  unfold energyMoment
  rw [← hh.tsum_add ht]
  apply tsum_congr
  intro n
  by_cases hn : n < R
  · simp only [lp.coeFn_sub, Pi.sub_apply, truncate_apply, if_pos hn,
      sub_self, map_zero, inner_zero_left, Complex.zero_re, add_zero]
  · simp only [lp.coeFn_sub, Pi.sub_apply, truncate_apply, if_neg hn,
      sub_zero, map_zero, inner_zero_left, Complex.zero_re, zero_add]

theorem sub_truncate_energyMoment_eq {CE : ℝ} (hCE : 0 ≤ CE)
    (R : ℕ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    energyMoment hCE (ψ - truncate R ψ) =
      energyMoment hCE ψ - energyMoment hCE (truncate R ψ) := by
  linarith only [truncate_add_tail_energyMoment hCE R ψ hψ]

theorem sub_truncate_energyMoment_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    Tendsto (fun R => energyMoment hCE (ψ - truncate R ψ)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := energyMoment hCE ψ)).sub
    (truncate_energyMoment_tendsto hCE ψ hψ)
  simp_rw [sub_truncate_energyMoment_eq hCE _ ψ hψ]
  simpa only [sub_self] using ht

theorem truncate_form_approximation {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    (∀ R, truncate R ψ ∈ (freeEnergy hCE).domain) ∧
    Tendsto (fun R => truncate R ψ) atTop (𝓝 ψ) ∧
    Tendsto (fun R => energyMoment hCE (ψ - truncate R ψ)) atTop (𝓝 0) :=
  ⟨fun R => truncate_mem_freeEnergy hCE R ψ, truncate_tendsto ψ,
    sub_truncate_energyMoment_tendsto hCE ψ hψ⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyTruncation
end
