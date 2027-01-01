import RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyTruncation
import RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyLowerSemicontinuity
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootTail
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEnergyDensity

open NativePhotonPhysicalField RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonGraphCore
open NativePhotonExponentialVector NativePhotonAnnihilationEnergy
open NativePhotonFiniteSpanEnergy NativePhotonEnergyTruncation
open NativePhotonEnergyLowerSemicontinuity NativePhotonWeightedInsertion
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open Filter
open scoped Topology BigOperators InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def graphPoint {CE : ℝ} (hCE : 0 ≤ CE) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier × Carrier :=
  (freeEnergy hCE).domain.subtype.prod (freeEnergy hCE).toFun

theorem graphPoint_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (x : (freeEnergy hCE).domain) :
    graphPoint hCE x = ((x : Carrier), freeEnergy hCE x) := rfl

def exponentialDomain {CE : ℝ} (hCE : 0 ≤ CE) (u : exponentialSpan) :
    (freeEnergy hCE).domain := ⟨(u : Carrier), exponentialSpan_mem_freeEnergy hCE u⟩

def exponentialGraph {CE : ℝ} (hCE : 0 ≤ CE) : Submodule ℂ (Carrier × Carrier) :=
  (freeEnergy hCE).graph ⊓ exponentialSpan.comap (LinearMap.fst ℂ Carrier Carrier)

theorem exponential_graphPoint_mem {CE : ℝ} (hCE : 0 ≤ CE) (u : exponentialSpan) :
    graphPoint hCE (exponentialDomain hCE u) ∈ exponentialGraph hCE := by
  change ((u : Carrier), freeEnergy hCE (exponentialDomain hCE u)) ∈
      (freeEnergy hCE).graph ∧ (u : Carrier) ∈ exponentialSpan
  exact ⟨(freeEnergy hCE).mem_graph (exponentialDomain hCE u), u.property⟩

def singleGraph {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    Sector n →L[ℂ] Carrier × Carrier :=
  (lp.singleContinuousLinearMap ℂ Sector 2 n).prod
    ((lp.singleContinuousLinearMap ℂ Sector 2 n).comp (energy hCE n))

theorem singleGraph_apply {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    singleGraph hCE n f = (lp.single 2 n f, lp.single 2 n (energy hCE n f)) := rfl

def HomogeneousGraphApproximation {CE : ℝ} (hCE : 0 ≤ CE) : Prop :=
  ∀ (n : ℕ) (g : Sector 1), ∃ u : ℕ → exponentialSpan,
    Tendsto (fun k => graphPoint hCE (exponentialDomain hCE (u k))) atTop
      (𝓝 (singleGraph hCE n (exponentialSector g n)))

theorem homogeneous_graph_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE) (n : ℕ) (g : Sector 1) :
    singleGraph hCE n (exponentialSector g n) ∈
      (exponentialGraph hCE).topologicalClosure := by
  obtain ⟨u, hu⟩ := hroot n g
  change singleGraph hCE n (exponentialSector g n) ∈
    closure (exponentialGraph hCE : Set (Carrier × Carrier))
  exact mem_closure_of_tendsto hu
    (Eventually.of_forall (fun k => exponential_graphPoint_mem hCE (u k)))

theorem single_graph_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE) (n : ℕ) (f : Sector n) :
    singleGraph hCE n f ∈ (exponentialGraph hCE).topologicalClosure := by
  let T : Submodule ℂ (Sector n) :=
    (exponentialGraph hCE).topologicalClosure.comap (singleGraph hCE n).toLinearMap
  have hT : IsClosed (T : Set (Sector n)) :=
    (exponentialGraph hCE).isClosed_topologicalClosure.preimage (singleGraph hCE n).continuous
  have hs : Submodule.span ℂ (Set.range (fun g : Sector 1 => exponentialSector g n)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact homogeneous_graph_mem_closure hCE hroot n g
  have ht : (⊤ : Submodule ℂ (Sector n)) ≤ T := by
    simpa only [exponentialSectors_span_dense] using
      (Submodule.span ℂ (Set.range (fun g : Sector 1 => exponentialSector g n))).topologicalClosure_minimal hs hT
  exact ht (show f ∈ (⊤ : Submodule ℂ (Sector n)) from trivial)

theorem truncate_graph_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE) (R : ℕ) (ψ : Carrier) :
    graphPoint hCE (truncateDomain (energy hCE) R ψ) ∈
      (exponentialGraph hCE).topologicalClosure := by
  change graphPoint hCE
    (∑ n ∈ Finset.range R,
      (⟨lp.single 2 n (ψ n), single_mem_maximalDomain (energy hCE) n (ψ n)⟩ :
        (freeEnergy hCE).domain)) ∈ _
  rw [map_sum]
  apply (exponentialGraph hCE).topologicalClosure.sum_mem
  intro n hn
  rw [graphPoint_apply]
  simpa only [singleGraph_apply, freeEnergy, operator_single] using
    single_graph_mem_closure hCE hroot n (ψ n)

def exponentialEnergySet {CE : ℝ} (hCE : 0 ≤ CE) : Set (Carrier × ℝ) :=
  Set.range (fun u : exponentialSpan => ((u : Carrier), energyMoment hCE (u : Carrier)))

def graphEnergy (p : Carrier × Carrier) : Carrier × ℝ :=
  (p.1, (inner ℂ p.1 p.2).re)

theorem continuous_graphEnergy : Continuous graphEnergy :=
  continuous_fst.prodMk (Complex.continuous_re.comp
    (continuous_fst.inner (𝕜 := ℂ) continuous_snd))

theorem graphEnergy_mapsTo {CE : ℝ} (hCE : 0 ≤ CE) :
    Set.MapsTo graphEnergy (exponentialGraph hCE : Set (Carrier × Carrier))
      (exponentialEnergySet hCE) := by
  intro p hp
  change p ∈ (freeEnergy hCE).graph ∧ p.1 ∈ exponentialSpan at hp
  obtain ⟨x, rfl⟩ := ((freeEnergy hCE).mem_graph_iff').mp hp.1
  change ∃ u : exponentialSpan,
    ((u : Carrier), energyMoment hCE (u : Carrier)) =
      ((x : Carrier), (inner ℂ (x : Carrier) (freeEnergy hCE x)).re)
  refine ⟨⟨(x : Carrier), hp.2⟩, ?_⟩
  rw [energyMoment_eq_inner hCE x]

theorem graph_closure_energy_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (x : (freeEnergy hCE).domain)
    (hx : graphPoint hCE x ∈ (exponentialGraph hCE).topologicalClosure) :
    ((x : Carrier), energyMoment hCE (x : Carrier)) ∈
      closure (exponentialEnergySet hCE) := by
  have h := map_mem_closure continuous_graphEnergy hx (graphEnergy_mapsTo hCE)
  change ((x : Carrier), (inner ℂ (x : Carrier) (freeEnergy hCE x)).re) ∈
    closure (exponentialEnergySet hCE) at h
  simpa only [energyMoment_eq_inner] using h

theorem truncate_energy_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE) (R : ℕ) (ψ : Carrier) :
    (truncate R ψ, energyMoment hCE (truncate R ψ)) ∈
      closure (exponentialEnergySet hCE) := by
  simpa only [truncateDomain_coe] using
    graph_closure_energy_mem_closure hCE (truncateDomain (energy hCE) R ψ)
      (truncate_graph_mem_closure hCE hroot R ψ)

theorem finiteEnergy_energy_mem_closure {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    (ψ, energyMoment hCE ψ) ∈ closure (exponentialEnergySet hCE) := by
  have ht := (truncate_tendsto ψ).prodMk_nhds
    (truncate_energyMoment_tendsto hCE ψ hψ)
  exact isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall (fun R => truncate_energy_mem_closure hCE hroot R ψ))

theorem exponential_energy_approximants {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ∃ u : ℕ → exponentialSpan,
      Tendsto (fun k => (u k : Carrier)) atTop (𝓝 ψ) ∧
      Tendsto (fun k => energyMoment hCE (u k : Carrier)) atTop
        (𝓝 (energyMoment hCE ψ)) := by
  classical
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    (finiteEnergy_energy_mem_closure hCE hroot ψ hψ)
  change ∀ k, ∃ u : exponentialSpan,
    ((u : Carrier), energyMoment hCE (u : Carrier)) = v k at hv
  choose u hu using hv
  have he : (fun k => ((u k : Carrier), energyMoment hCE (u k : Carrier))) = v := funext hu
  rw [← he] at ht
  exact ⟨u, ht.fst_nhds, ht.snd_nhds⟩

theorem fullWeyl_finiteEnergy_of_homogeneousGraphApproximation {CE : ℝ} (hCE : 0 ≤ CE)
    (hroot : HomogeneousGraphApproximation hCE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasFiniteEnergy hCE (fullWeyl z ψ) ∧
      Real.sqrt (energyMoment hCE (fullWeyl z ψ)) ≤
        Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖ :=
  fullWeyl_finiteEnergy_of_exponential_energy_density hCE
    (fun v hv => exponential_energy_approximants hCE hroot v hv) z ψ hψ

theorem homogeneousGraphApproximation {CE : ℝ} (hCE : 0 ≤ CE) :
    HomogeneousGraphApproximation hCE := by
  intro n g
  obtain ⟨u, hu, ht⟩ :=
    NativePhotonCoherentRootTail.exists_single_sector_graph_approximation hCE n g
  refine ⟨u, ?_⟩
  simpa only [graphPoint_apply, exponentialDomain, singleGraph_apply] using ht

theorem actual_exponential_energy_approximants {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ∃ u : ℕ → exponentialSpan,
      Tendsto (fun k => (u k : Carrier)) atTop (𝓝 ψ) ∧
      Tendsto (fun k => energyMoment hCE (u k : Carrier)) atTop
        (𝓝 (energyMoment hCE ψ)) :=
  exponential_energy_approximants hCE (homogeneousGraphApproximation hCE) ψ hψ

theorem fullWeyl_finiteEnergy_energy_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasFiniteEnergy hCE (fullWeyl z ψ) ∧
      Real.sqrt (energyMoment hCE (fullWeyl z ψ)) ≤
        Real.sqrt (energyMoment hCE ψ) + ‖sqrtOnePhoton hCE z‖ * ‖ψ‖ :=
  fullWeyl_finiteEnergy_of_homogeneousGraphApproximation hCE
    (homogeneousGraphApproximation hCE) z ψ hψ

end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEnergyDensity
end
