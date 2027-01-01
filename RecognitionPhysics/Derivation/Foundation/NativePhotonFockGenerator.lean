import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEvolution
import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockGenerator

open Filter NativePhotonPhysicalField NativePhotonPhysicalEvolution
open NativePhotonFockEvolution NativePhotonGraphCore
open NativePhotonSourceHamiltonian
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open NativePhotonWeylSourceConjugacy
open scoped Topology ENNReal BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

theorem truncate_apply (R : ℕ) (ψ : Carrier) (n : ℕ) :
    truncate R ψ n = if n ∈ Finset.range R then ψ n else 0 := by
  classical
  simp only [truncate, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Finset.sum_pi_single]

theorem truncate_evolve {CE : ℝ} (hCE : 0 ≤ CE) (R : ℕ)
    (t : ℝ) (ψ : Carrier) :
    truncate R (evolve hCE t ψ) = evolve hCE t (truncate R ψ) := by
  classical
  apply lp.ext
  funext n
  simp only [truncate_apply, evolve_apply]
  split_ifs with hn
  · rfl
  · exact (map_zero (evolution hCE n t)).symm

theorem truncate_evolve_tendstoUniformly {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) :
    TendstoUniformly (fun (R : ℕ) (t : ℝ) => truncate R (evolve hCE t ψ))
      (fun t => evolve hCE t ψ) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hR := (Metric.tendsto_nhds.mp (truncate_tendsto ψ)) ε hε
  filter_upwards [hR] with R hR t
  rw [truncate_evolve]
  change dist (fockEvolution hCE t ψ) (fockEvolution hCE t (truncate R ψ)) < ε
  rw [(fockEvolution hCE t).isometry.dist_eq]
  exact (dist_comm ψ (truncate R ψ)).trans_lt hR

theorem single_evolution_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (t : ℝ) (f : Sector n) :
    HasDerivAt (fun s : ℝ => lp.single 2 n (evolution hCE n s f))
      (lp.single 2 n ((-Complex.I) • energy hCE n (evolution hCE n t f))) t := by
  exact (((lp.singleContinuousLinearMap ℂ Sector 2 n).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    t (evolution_apply_hasDerivAt hCE n t f)

theorem truncated_evolution_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (R : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => truncate R (evolve hCE s (ψ : Carrier)))
      (truncate R (evolve hCE t ((-Complex.I) • freeEnergy hCE ψ))) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.range R)
    (fun n (_ : n ∈ Finset.range R) =>
      single_evolution_hasDerivAt hCE n t ((ψ : Carrier) n))
  simpa only [truncate, evolve_apply, lp.coeFn_smul, Pi.smul_apply,
    freeEnergy_apply, map_smul, sector_energy_commute] using hd

theorem evolve_hasDerivAt_generator {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evolve hCE s (ψ : Carrier))
      (evolve hCE t ((-Complex.I) • freeEnergy hCE ψ)) t := by
  exact hasDerivAt_of_tendstoUniformly
    (truncate_evolve_tendstoUniformly hCE ((-Complex.I) • freeEnergy hCE ψ))
    (Eventually.of_forall fun R s => truncated_evolution_hasDerivAt hCE ψ R s)
    (fun s => truncate_tendsto (evolve hCE s (ψ : Carrier))) t

theorem evolve_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evolve hCE s (ψ : Carrier))
      ((-Complex.I) • freeEnergy hCE
        ⟨evolve hCE t (ψ : Carrier), evolve_freeEnergy_domain hCE t ψ⟩) t := by
  have hm : evolve hCE t ((-Complex.I) • freeEnergy hCE ψ) =
      (-Complex.I) • evolve hCE t (freeEnergy hCE ψ) := by
    apply lp.ext
    funext n
    simp only [evolve_apply, lp.coeFn_smul, Pi.smul_apply]
    exact map_smul (evolution hCE n t) (-Complex.I) ((freeEnergy hCE ψ) n)
  have he := evolve_freeEnergy hCE t ψ
  have hs := congrArg (fun v : Carrier => (-Complex.I) • v) he
  exact (evolve_hasDerivAt_generator hCE ψ t).congr_deriv (hm.trans hs)

theorem sourceEvolution_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sourceEvolution hCE z s (ψ : Carrier))
      ((-Complex.I) • hamiltonian hCE z 1
        ⟨sourceEvolution hCE z t (ψ : Carrier),
          sourceEvolution_mem_domain hCE z t ψ⟩) t := by
  let w : (freeEnergy hCE).domain :=
    ⟨fullWeyl z (ψ : Carrier),
      (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩
  have hd := ((((fullWeyl z).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars
    ℝ).hasFDerivAt).comp_hasDerivAt t
      (evolve_hasDerivAt hCE w t)
  have he : (fullWeyl z).symm
      ((-Complex.I) • freeEnergy hCE
        ⟨evolve hCE t (w : Carrier), evolve_freeEnergy_domain hCE t w⟩) =
      (-Complex.I) • hamiltonian hCE z 1
        ⟨sourceEvolution hCE z t (ψ : Carrier),
          sourceEvolution_mem_domain hCE z t ψ⟩ := by
    rw [map_smul, hamiltonian_eq_weyl_freeEnergy]
    apply congrArg (fun v : Carrier => (-Complex.I) • (fullWeyl z).symm v)
    apply congrArg (freeEnergy hCE)
    apply Subtype.ext
    simp only [w, sourceEvolution_apply, fockEvolution_apply,
      LinearIsometryEquiv.apply_symm_apply]
  change HasDerivAt (fun s : ℝ => (fullWeyl z).symm
      (evolve hCE s (w : Carrier)))
    ((fullWeyl z).symm ((-Complex.I) • freeEnergy hCE
      ⟨evolve hCE t (w : Carrier), evolve_freeEnergy_domain hCE t w⟩)) t at hd
  rw [he] at hd
  exact hd

local instance cachedSectorNormedSpace_CONTACT139 (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance

local instance cachedCarrierNormedSpace_CONTACT139 : NormedSpace ℂ Carrier := inferInstance

end RecognitionPhysics.Derivation.Foundation.NativePhotonFockGenerator
end
