import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergyBound
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyLowerSemicontinuity

open NativePhotonPhysicalField NativePhotonAnnihilationEnergy
open NativePhotonWeightedInsertion NativePhotonFiniteSpanEnergy
open NativePhotonFiniteSpanEnergyBound
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open Filter
open scoped Topology BigOperators InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem continuous_sectorEnergy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    Continuous (fun ψ : Carrier => (inner ℂ (ψ n) (energy hCE n (ψ n))).re) := by
  have hn : Continuous (fun ψ : Carrier => ψ n) :=
    (continuous_apply n).comp
      (lp.uniformContinuous_coe (E := Sector) (p := 2)).continuous
  exact Complex.continuous_re.comp
    (hn.inner (𝕜 := ℂ) ((energy hCE n).continuous.comp hn))

theorem finiteSum_le_energyMoment {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) (s : Finset ℕ) :
    (∑ n ∈ s, (inner ℂ (ψ n) (energy hCE n (ψ n))).re) ≤
      energyMoment hCE ψ := by
  exact Summable.sum_le_tsum s (fun n _ => energy_nonneg hCE n (ψ n)) hψ

theorem hasFiniteEnergy_energyMoment_le_of_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (u : ℕ → Carrier) (ψ : Carrier) (b : ℕ → ℝ) (C : ℝ)
    (hu : Tendsto u atTop (𝓝 ψ)) (hb : Tendsto b atTop (𝓝 C))
    (hfinite : ∀ k, HasFiniteEnergy hCE (u k))
    (hbound : ∀ k, energyMoment hCE (u k) ≤ b k) :
    HasFiniteEnergy hCE ψ ∧ energyMoment hCE ψ ≤ C := by
  have hs : ∀ s : Finset ℕ,
      (∑ n ∈ s, (inner ℂ (ψ n) (energy hCE n (ψ n))).re) ≤ C := by
    intro s
    have hc : Continuous (fun v : Carrier =>
        ∑ n ∈ s, (inner ℂ (v n) (energy hCE n (v n))).re) :=
      continuous_finset_sum s (fun n _ => continuous_sectorEnergy hCE n)
    exact le_of_tendsto_of_tendsto' ((hc.tendsto ψ).comp hu) hb
      (fun k => (finiteSum_le_energyMoment hCE (u k) (hfinite k) s).trans (hbound k))
  have hψ : HasFiniteEnergy hCE ψ :=
    summable_of_sum_le (fun n => energy_nonneg hCE n (ψ n)) hs
  exact ⟨hψ, Summable.tsum_le_of_sum_le hψ hs⟩

theorem hasFiniteEnergy_energyMoment_le_of_uniform_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (u : ℕ → Carrier) (ψ : Carrier) (C : ℝ)
    (hu : Tendsto u atTop (𝓝 ψ))
    (hfinite : ∀ k, HasFiniteEnergy hCE (u k))
    (hbound : ∀ k, energyMoment hCE (u k) ≤ C) :
    HasFiniteEnergy hCE ψ ∧ energyMoment hCE ψ ≤ C :=
  hasFiniteEnergy_energyMoment_le_of_tendsto hCE u ψ (fun _ => C) C
    hu tendsto_const_nhds hfinite hbound

theorem hasFiniteEnergy_of_exponential_approximants {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (u : ℕ → exponentialSpan)
    (hu : Tendsto (fun k => (u k : Carrier)) atTop (𝓝 ψ))
    (hq : Tendsto (fun k => energyMoment hCE (u k : Carrier)) atTop
      (𝓝 (energyMoment hCE ψ))) : HasFiniteEnergy hCE ψ := by
  exact (hasFiniteEnergy_energyMoment_le_of_tendsto hCE
    (fun k => (u k : Carrier)) ψ (fun k => energyMoment hCE (u k : Carrier))
    (energyMoment hCE ψ) hu hq
    (fun k => freeEnergy_hasFiniteEnergy hCE
      ⟨(u k : Carrier), exponentialSpan_mem_freeEnergy hCE (u k)⟩)
    (fun _ => le_rfl)).1

theorem fullWeyl_energy_bound_of_exponential_approximants {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (u : ℕ → exponentialSpan)
    (hu : Tendsto (fun k => (u k : Carrier)) atTop (𝓝 ψ))
    (hq : Tendsto (fun k => energyMoment hCE (u k : Carrier)) atTop
      (𝓝 (energyMoment hCE ψ))) :
    HasFiniteEnergy hCE (fullWeyl z ψ) ∧
      Real.sqrt (energyMoment hCE (fullWeyl z ψ)) ≤
        Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖ := by
  have hw : Tendsto (fun k => fullWeyl z (u k : Carrier)) atTop
      (𝓝 (fullWeyl z ψ)) := ((fullWeyl z).continuous.tendsto ψ).comp hu
  have hn : Tendsto (fun k => ‖sqrtOnePhoton hCE z‖ * ‖(u k : Carrier)‖)
      atTop (𝓝 (‖sqrtOnePhoton hCE z‖ * ‖ψ‖)) :=
    tendsto_const_nhds.mul hu.norm
  have hb : Tendsto (fun k =>
      (Real.sqrt (energyMoment hCE (u k : Carrier)) +
        ‖sqrtOnePhoton hCE z‖ * ‖(u k : Carrier)‖) ^ 2) atTop
      (𝓝 ((Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖) ^ 2)) :=
    (hq.sqrt.add hn).pow 2
  obtain ⟨hfinite, hbound⟩ := hasFiniteEnergy_energyMoment_le_of_tendsto hCE
    (fun k => fullWeyl z (u k : Carrier)) (fullWeyl z ψ)
    (fun k => (Real.sqrt (energyMoment hCE (u k : Carrier)) +
      ‖sqrtOnePhoton hCE z‖ * ‖(u k : Carrier)‖) ^ 2)
    ((Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖) ^ 2)
    hw hb (fun k => fullWeyl_exponentialSpan_hasFiniteEnergy hCE z (u k))
    (fun k => fullWeyl_exponentialSpan_energy_le_sq hCE z (u k))
  refine ⟨hfinite, Real.sqrt_le_iff.mpr ⟨?_, hbound⟩⟩
  exact add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem fullWeyl_finiteEnergy_of_exponential_energy_density {CE : ℝ} (hCE : 0 ≤ CE)
    (hdensity : ∀ ψ : Carrier, HasFiniteEnergy hCE ψ →
      ∃ u : ℕ → exponentialSpan,
        Tendsto (fun k => (u k : Carrier)) atTop (𝓝 ψ) ∧
        Tendsto (fun k => energyMoment hCE (u k : Carrier)) atTop
          (𝓝 (energyMoment hCE ψ)))
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasFiniteEnergy hCE (fullWeyl z ψ) ∧
      Real.sqrt (energyMoment hCE (fullWeyl z ψ)) ≤
        Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖ := by
  obtain ⟨u, hu, hq⟩ := hdensity ψ hψ
  exact fullWeyl_energy_bound_of_exponential_approximants hCE z ψ u hu hq

end RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyLowerSemicontinuity

end
