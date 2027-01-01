import RecognitionPhysics.Derivation.Foundation.NativePhotonFockGenerator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGeneratorDomain

open NativePhotonPhysicalField NativePhotonPhysicalEvolution
open NativePhotonFockEvolution NativePhotonFockGenerator
open NativePhotonSourceHamiltonian NativePhotonWeylSourceConjugacy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

def sectorEval (n : ℕ) : Carrier →L[ℂ] Sector n :=
  ({ toFun := fun ψ => ψ n
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Carrier →ₗ[ℂ] Sector n).mkContinuous 1
    (fun ψ => by
      simpa only [one_mul] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ n)

@[simp] theorem sectorEval_apply (n : ℕ) (ψ : Carrier) : sectorEval n ψ = ψ n := rfl

theorem freeEnergy_domain_of_hasDerivAt_zero {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ v : Carrier) (hd : HasDerivAt (fun t : ℝ => evolve hCE t ψ) v 0) :
    ∃ hψ : ψ ∈ (freeEnergy hCE).domain,
      freeEnergy hCE ⟨ψ, hψ⟩ = Complex.I • v := by
  have hv (n : ℕ) : v n = (-Complex.I) • energy hCE n (ψ n) := by
    have hn := ((sectorEval n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t : ℝ => evolution hCE n t (ψ n)) (v n) 0 at hn
    have he : HasDerivAt (fun t : ℝ => evolution hCE n t (ψ n))
        ((-Complex.I) • energy hCE n (ψ n)) 0 := by
      simpa only [evolution_zero, ContinuousLinearMap.one_apply] using
        evolution_apply_hasDerivAt hCE n 0 (ψ n)
    exact hn.unique he
  have hc (n : ℕ) : energy hCE n (ψ n) = (Complex.I • v) n := by
    simp only [lp.coeFn_smul, Pi.smul_apply, hv, smul_smul]
    simp
  have hψ : ψ ∈ (freeEnergy hCE).domain := by
    rw [freeEnergy_domain]
    have hf : (fun n => energy hCE n (ψ n)) = ⇑(Complex.I • v) :=
      funext hc
    rw [hf]
    exact lp.memℓp (Complex.I • v)
  refine ⟨hψ, ?_⟩
  apply lp.ext
  funext n
  exact hc n

theorem evolve_differentiableAt_zero_iff {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) :
    DifferentiableAt ℝ (fun t : ℝ => evolve hCE t ψ) 0 ↔
      ψ ∈ (freeEnergy hCE).domain := by
  constructor
  · intro hd
    exact (freeEnergy_domain_of_hasDerivAt_zero hCE ψ _ hd.hasDerivAt).choose
  · intro hψ
    exact (evolve_hasDerivAt_generator hCE ⟨ψ, hψ⟩ 0).differentiableAt

theorem source_domain_of_hasDerivAt_zero {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ v : Carrier)
    (hd : HasDerivAt (fun t : ℝ => sourceEvolution hCE z t ψ) v 0) :
    ∃ hψ : ψ ∈ (freeEnergy hCE).domain,
      hamiltonian hCE z 1 ⟨ψ, hψ⟩ = Complex.I • v := by
  have hw := (((fullWeyl z).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t : ℝ => fullWeyl z (sourceEvolution hCE z t ψ))
    (fullWeyl z v) 0 at hw
  have hw' : HasDerivAt (fun t : ℝ => evolve hCE t (fullWeyl z ψ))
      (fullWeyl z v) 0 := by
    simpa only [sourceEvolution_apply, LinearIsometryEquiv.apply_symm_apply,
      fockEvolution_apply] using hw
  obtain ⟨hwψ, hBw⟩ := freeEnergy_domain_of_hasDerivAt_zero hCE
    (fullWeyl z ψ) (fullWeyl z v) hw'
  have hψ := (fullWeyl_mem_freeEnergy_iff hCE z ψ).mp hwψ
  refine ⟨hψ, ?_⟩
  rw [hamiltonian_eq_weyl_freeEnergy, hBw, map_smul,
    LinearIsometryEquiv.symm_apply_apply]

theorem sourceEvolution_differentiableAt_zero_iff {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) :
    DifferentiableAt ℝ (fun t : ℝ => sourceEvolution hCE z t ψ) 0 ↔
      ψ ∈ (freeEnergy hCE).domain := by
  constructor
  · intro hd
    exact (source_domain_of_hasDerivAt_zero hCE z ψ _ hd.hasDerivAt).choose
  · intro hψ
    exact (sourceEvolution_hasDerivAt hCE z ⟨ψ, hψ⟩ 0).differentiableAt

end RecognitionPhysics.Derivation.Foundation.NativePhotonGeneratorDomain
end
