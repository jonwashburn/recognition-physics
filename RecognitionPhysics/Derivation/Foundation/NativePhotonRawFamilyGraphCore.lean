import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian
import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyGraphCore

open Filter LinearPMap NativePhotonPhysicalField
open RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonGraphCore NativePhotonRawFamily
open NativePhotonRawFamilyHamiltonian NativePhotonCoupledOperator
open scoped Topology InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

variable {ι : Type*} [Fintype ι]
variable {CE : ℝ} (hCE : 0 ≤ CE)
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

theorem interaction_truncate_tendsto
    (psi : (freeEnergy hCE).domain) :
    Tendsto (fun R => interaction hCE c h ell
      (truncateDomain (energy hCE) R (psi : Carrier))) atTop
        (𝓝 (interaction hCE c h ell psi)) := by
  apply relative_value_tendsto (freeEnergy hCE) (interaction hCE c h ell)
    (totalWeight c)
    (fieldLoad hCE c h ell + energyLoad c h)
    (fun x => ?_)
    (fun R => truncateDomain (energy hCE) R (psi : Carrier)) psi
    (truncateDomain_tendsto (energy hCE) psi)
    (operator_truncateDomain_tendsto (energy hCE) psi)
  simpa only [mul_one, div_one] using
    interaction_relative_bound hCE c h ell x 1 zero_lt_one

theorem hamiltonian_truncate_tendsto
    (psi : (freeEnergy hCE).domain) :
    Tendsto (fun R => hamiltonian hCE c h ell
      (truncateDomain (energy hCE) R (psi : Carrier))) atTop
        (𝓝 (hamiltonian hCE c h ell psi)) := by
  have hfree := operator_truncateDomain_tendsto (energy hCE) psi
  have hinteraction := interaction_truncate_tendsto hCE c h ell psi
  simpa only [hamiltonian_apply] using hfree.add hinteraction

theorem hamiltonian_truncate_graph_tendsto
    (psi : (freeEnergy hCE).domain) :
    Tendsto (fun R =>
      ((truncateDomain (energy hCE) R (psi : Carrier) : Carrier),
        hamiltonian hCE c h ell
          (truncateDomain (energy hCE) R (psi : Carrier)))) atTop
      (𝓝 ((psi : Carrier), hamiltonian hCE c h ell psi)) :=
  (truncateDomain_tendsto (energy hCE) psi).prodMk_nhds
    (hamiltonian_truncate_tendsto hCE c h ell psi)

theorem closure_finiteCoreGraph_hamiltonian :
    closure (finiteCoreGraph (hamiltonian hCE c h ell)) =
      ((hamiltonian hCE c h ell).graph : Set (Carrier × Carrier)) := by
  apply Set.Subset.antisymm
  · have hclosed : _root_.IsClosed
        ((hamiltonian hCE c h ell).graph : Set (Carrier × Carrier)) :=
      (hamiltonian_isSelfAdjoint hCE c h ell).isClosed
    exact hclosed.closure_subset_iff.mpr (finiteCoreGraph_subset_graph _)
  · intro p hp
    obtain ⟨psi, rfl⟩ :=
      (LinearPMap.mem_graph_iff' (hamiltonian hCE c h ell)).mp hp
    apply mem_closure_of_tendsto
      (hamiltonian_truncate_graph_tendsto hCE c h ell psi)
    exact Eventually.of_forall fun R =>
      ⟨truncateDomain (energy hCE) R (psi : Carrier),
        truncateDomain_mem_core (energy hCE) R (psi : Carrier), rfl⟩

theorem plusBounded_truncate_tendsto (V : Carrier →L[ℂ] Carrier)
    (psi : (freeEnergy hCE).domain) :
    Tendsto (fun R => plusBounded hCE c h ell V
      (truncateDomain (energy hCE) R (psi : Carrier))) atTop
        (𝓝 (plusBounded hCE c h ell V psi)) := by
  have hH := hamiltonian_truncate_tendsto hCE c h ell psi
  have hV := V.continuous.continuousAt.tendsto.comp
    (truncateDomain_tendsto (energy hCE) psi)
  simpa only [plusBounded_apply] using hH.add hV

theorem plusBounded_truncate_graph_tendsto (V : Carrier →L[ℂ] Carrier)
    (psi : (freeEnergy hCE).domain) :
    Tendsto (fun R =>
      ((truncateDomain (energy hCE) R (psi : Carrier) : Carrier),
        plusBounded hCE c h ell V
          (truncateDomain (energy hCE) R (psi : Carrier)))) atTop
      (𝓝 ((psi : Carrier), plusBounded hCE c h ell V psi)) :=
  (truncateDomain_tendsto (energy hCE) psi).prodMk_nhds
    (plusBounded_truncate_tendsto hCE c h ell V psi)

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyGraphCore
