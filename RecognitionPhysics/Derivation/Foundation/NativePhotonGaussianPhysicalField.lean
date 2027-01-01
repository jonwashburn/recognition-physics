import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianClosedGraph
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialOperatorCore

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianPhysicalField

open Filter MeasureTheory NativePhotonPhysicalField NativePhotonCreation
open NativePhotonFockOperators NativePhotonExponentialVector NativePhotonWeightedInsertion
open NativePhotonWeightedFieldHamiltonian NativePhotonGaussianEmbedding
open NativePhotonGaussianFieldCore NativePhotonGaussianClosedGraph
open NativePhotonGraphCore NativePhotonExponentialEnergyDensity NativePhotonExponentialOperatorCore
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def compatibleDomain {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) : Submodule ℂ (freeEnergy hCE).domain :=
  (embeddedGraph (sourceEmbedding (sqrtOnePhoton hCE h) hg).toContinuousLinearMap
    (fun x : ℝ => (‖sqrtOnePhoton hCE h‖ : ℂ) * x)).comap
      ((freeEnergy hCE).domain.subtype.prod (fieldOnFree hCE h))

theorem exponential_mem_compatible {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (g : Sector 1) :
    (⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩ :
      (freeEnergy hCE).domain) ∈ compatibleDomain hCE h hg := by
  exact sourceEmbedding_field_exponential (sqrtOnePhoton hCE h) hg g

theorem span_mem_compatible {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ψ : (freeEnergy hCE).domain)
    (hψ : (ψ : Carrier) ∈ exponentialSpan) : ψ ∈ compatibleDomain hCE h hg := by
  classical
  obtain ⟨a, ha⟩ := hψ
  let v : (freeEnergy hCE).domain := ∑ g ∈ a.support, a g •
    (⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩ :
      (freeEnergy hCE).domain)
  have hv : (v : Carrier) = (ψ : Carrier) := by
    change ((freeEnergy hCE).domain.subtype v) = (ψ : Carrier)
    simpa only [v, map_sum, map_smul, Submodule.subtype_apply,
      synthesis, Finsupp.linearCombination_apply, Finsupp.sum] using ha
  have he : v = ψ := Subtype.ext hv
  rw [← he]
  exact (compatibleDomain hCE h hg).sum_mem fun g _ =>
    (compatibleDomain hCE h hg).smul_mem _ (exponential_mem_compatible hCE h hg g)

theorem physical_field_coordinate {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ψ : (freeEnergy hCE).domain) :
    sourceEmbedding (sqrtOnePhoton hCE h) hg (fieldOnFree hCE h ψ)
      =ᵐ[standardGaussian] fun x => ((‖sqrtOnePhoton hCE h‖ : ℂ) * x) •
        sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x := by
  classical
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp
    (graphPoint_mem_exponentialGraph_closure hCE ψ)
  have hq (n : ℕ) : ∃ u : (freeEnergy hCE).domain,
      p n = ((u : Carrier), freeEnergy hCE u) ∧ (u : Carrier) ∈ exponentialSpan := by
    have hn := hp n
    change p n ∈ (freeEnergy hCE).graph ∧ (p n).1 ∈ exponentialSpan at hn
    obtain ⟨u, hu⟩ := (LinearPMap.mem_graph_iff' (freeEnergy hCE)).mp hn.1
    refine ⟨u, hu.symm, ?_⟩
    simpa only [← hu] using hn.2
  choose u hu hs using hq
  have he : p = fun n => ((u n : Carrier), freeEnergy hCE (u n)) := funext hu
  rw [he] at ht
  have hψ : Tendsto (fun n => (u n : Carrier)) atTop (𝓝 (ψ : Carrier)) := ht.fst_nhds
  have hB : Tendsto (fun n => freeEnergy hCE (u n)) atTop (𝓝 (freeEnergy hCE ψ)) :=
    ht.snd_nhds
  have hV := relative_value_tendsto (freeEnergy hCE) (fieldOnFree hCE h)
    1 (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / 1)
    (fun v => fieldOnFree_norm_le hCE h v 1 zero_lt_one) u ψ hψ hB
  apply embeddedGraph_mem_of_tendsto
    (sourceEmbedding (sqrtOnePhoton hCE h) hg).toContinuousLinearMap
    (fun x : ℝ => (‖sqrtOnePhoton hCE h‖ : ℂ) * x)
    (fun n => (u n : Carrier)) (fun n => fieldOnFree hCE h (u n))
    (ψ : Carrier) (fieldOnFree hCE h ψ) hψ hV
  intro n
  exact span_mem_compatible hCE h hg (u n) (hs n)

theorem physical_coordinate_memLp {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (hg : sqrtOnePhoton hCE h ≠ 0) (ψ : (freeEnergy hCE).domain) :
    MemLp (fun x : ℝ => ((‖sqrtOnePhoton hCE h‖ : ℂ) * x) •
      sourceEmbedding (sqrtOnePhoton hCE h) hg (ψ : Carrier) x) 2 standardGaussian :=
  MemLp.ae_eq (physical_field_coordinate hCE h hg ψ)
    (Lp.memLp (sourceEmbedding (sqrtOnePhoton hCE h) hg (fieldOnFree hCE h ψ)))

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianPhysicalField
