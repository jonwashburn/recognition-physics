import RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumImageBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawCenteredImageBound

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonRawFamilyHamiltonian
open NativePhotonWeightedFieldHamiltonian NativePhotonFockEnergyBounds
open NativePhotonAnnihilationEnergy NativePhotonGaussianEmbedding
open NativePhotonGaussianRawImage NativePhotonRawOnFree
open RecognitionPhysics.Cost.RawContactTail
open scoped BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ GaussianCarrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_centered_norm_le_field (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ - (rawF ell : ℂ) • (ψ : Carrier)‖ ≤
      ‖fieldOnFree hCE h ψ‖ := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simpa only [LinearMap.smul_apply, Submodule.subtype_apply, sub_self, norm_zero]
      using norm_nonneg (fieldOnFree hCE h ψ)
  · rw [raw_of_ne_zero hCE h ell hg]
    let E := sourceEmbedding (sqrtOnePhoton hCE h) hg
    change ‖nativeRawValue hCE h hg ell ψ - (rawF ell : ℂ) • (ψ : Carrier)‖ ≤ _
    calc
      _ = ‖E (nativeRawValue hCE h hg ell ψ - (rawF ell : ℂ) • (ψ : Carrier))‖ :=
        (E.norm_map _).symm
      _ = ‖physicalRawValue hCE h hg ell ψ - (rawF ell : ℂ) • E (ψ : Carrier)‖ := by
        rw [map_sub, map_smul]
        change ‖sourceEmbedding _ hg (nativeRawValue hCE h hg ell ψ) - _‖ = _
        rw [embedding_nativeRawValue]
      _ ≤ _ := physicalRaw_centered_norm_le hCE h hg ell ψ

theorem field_kernel_norm_le (h : Sector 1)
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖fieldOnFree hCE h ψ‖ ≤ ‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ := by
  have he : energyMoment hCE (ψ : Carrier) = 0 := by
    rw [energyMoment_eq_inner hCE ψ, hψ]
    simp only [inner_zero_right, Complex.zero_re]
  have hf := fieldValue_norm_le hCE h (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)
  rw [← fieldOnFree_apply, he, Real.sqrt_zero, mul_zero, mul_zero, add_zero] at hf
  exact hf

theorem raw_centered_kernel_norm_le (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖raw hCE h ell ψ - (rawF ell : ℂ) • (ψ : Carrier)‖ ≤
      ‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ :=
  (raw_centered_norm_le_field hCE h ell ψ).trans (field_kernel_norm_le hCE h ψ hψ)

variable {ι : Type*} [Fintype ι]
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

def constantPrice : ℝ := ∑ i, c i * rawF (ell i)

def fluctuationLoad : ℝ := ∑ i, |c i| * ‖sqrtOnePhoton hCE (h i)‖

theorem fluctuationLoad_nonneg : 0 ≤ fluctuationLoad hCE c h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem interaction_centered_eq (ψ : (freeEnergy hCE).domain) :
    interaction hCE c h ell ψ - (constantPrice c ell : ℂ) • (ψ : Carrier) =
      ∑ i, (c i : ℂ) • (raw hCE (h i) (ell i) ψ -
        (rawF (ell i) : ℂ) • (ψ : Carrier)) := by
  simp only [interaction_apply, constantPrice, Complex.ofReal_sum, Finset.sum_smul,
    smul_sub, smul_smul, Complex.ofReal_mul, Finset.sum_sub_distrib]

theorem interaction_centered_kernel_norm_le
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖interaction hCE c h ell ψ - (constantPrice c ell : ℂ) • (ψ : Carrier)‖ ≤
      fluctuationLoad hCE c h * ‖(ψ : Carrier)‖ := by
  rw [interaction_centered_eq]
  calc
    _ ≤ ∑ i, ‖(c i : ℂ) • (raw hCE (h i) (ell i) ψ -
        (rawF (ell i) : ℂ) • (ψ : Carrier))‖ := norm_sum_le _ _
    _ ≤ ∑ i, |c i| * (‖sqrtOnePhoton hCE (h i)‖ * ‖(ψ : Carrier)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (raw_centered_kernel_norm_le hCE (h i) (ell i) ψ hψ) (abs_nonneg _)
    _ = _ := by
      simp only [fluctuationLoad, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem hamiltonian_centered_kernel_norm_le
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖hamiltonian hCE c h ell ψ - (constantPrice c ell : ℂ) • (ψ : Carrier)‖ ≤
      fluctuationLoad hCE c h * ‖(ψ : Carrier)‖ := by
  rw [NativePhotonRawFamilyHamiltonian.hamiltonian_apply, hψ, zero_add]
  exact interaction_centered_kernel_norm_le hCE c h ell ψ hψ

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawCenteredImageBound
