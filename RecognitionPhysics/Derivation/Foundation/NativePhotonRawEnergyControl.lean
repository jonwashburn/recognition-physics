import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamily

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawEnergyControl

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonRawOnFree NativePhotonGaussianEmbedding
open NativePhotonGaussianRawImage NativePhotonWeightedFieldHamiltonian
open NativePhotonAnnihilationEnergy NativePhotonFockEnergyBounds
open NativePhotonFieldRelativeBound
open NativePhotonPhysicalVacuum
open RecognitionPhysics.Cost.RawContactTail
set_option autoImplicit false

local instance : NormedSpace ℂ Carrier := inferInstance
local instance : Module ℂ Carrier := (inferInstance : NormedSpace ℂ Carrier).toModule
variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_centered_norm_le (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ - (rawF ell : ℂ) • (ψ : Carrier)‖ ≤
      ‖fieldOnFree hCE h ψ‖ := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [raw_of_ne_zero hCE h ell hg]
    rw [← (sourceEmbedding (sqrtOnePhoton hCE h) hg).norm_map
      (rawOnFree hCE h hg ell ψ - (rawF ell : ℂ) • (ψ : Carrier))]
    rw [map_sub, map_smul]
    change ‖sourceEmbedding _ hg (nativeRawValue hCE h hg ell ψ) -
      (rawF ell : ℂ) • sourceEmbedding _ hg (ψ : Carrier)‖ ≤ _
    rw [embedding_nativeRawValue]
    exact physicalRaw_centered_norm_le hCE h hg ell ψ

theorem raw_same_load_difference_norm (h k : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ - raw hCE k ell ψ‖ ≤
      ‖fieldOnFree hCE h ψ‖ + ‖fieldOnFree hCE k ψ‖ := by
  have he : raw hCE h ell ψ - raw hCE k ell ψ =
      (raw hCE h ell ψ - (rawF ell : ℂ) • (ψ : Carrier)) -
        (raw hCE k ell ψ - (rawF ell : ℂ) • (ψ : Carrier)) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add
    (raw_centered_norm_le hCE h ell ψ) (raw_centered_norm_le hCE k ell ψ))

theorem fieldOnFree_energy_bound (h : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖fieldOnFree hCE h ψ‖ ≤ ‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ +
      2 * (‖h‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
  rw [fieldOnFree_apply]
  exact fieldValue_norm_le hCE h (ψ : Carrier) (freeEnergy_hasFiniteEnergy hCE ψ)

theorem sourceFieldOnFree_energy_bound (z : Sector 1)
    (ψ : (freeEnergy hCE).domain) :
    ‖sourceFieldOnFree hCE z ψ‖ ≤ ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
      2 * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
  rw [sourceFieldOnFree_apply]
  exact sourceFieldValue_norm_le hCE z (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)

theorem raw_same_load_energy_bound (h k : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ - raw hCE k ell ψ‖ ≤
      (‖sqrtOnePhoton hCE h‖ + ‖sqrtOnePhoton hCE k‖) * ‖(ψ : Carrier)‖ +
        2 * ((‖h‖ + ‖k‖) * Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
  calc
    _ ≤ ‖fieldOnFree hCE h ψ‖ + ‖fieldOnFree hCE k ψ‖ :=
      raw_same_load_difference_norm hCE h k ell ψ
    _ ≤ (‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ +
          2 * (‖h‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)))) +
        (‖sqrtOnePhoton hCE k‖ * ‖(ψ : Carrier)‖ +
          2 * (‖k‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)))) :=
      add_le_add (fieldOnFree_energy_bound hCE h ψ) (fieldOnFree_energy_bound hCE k ψ)
    _ = _ := by ring

theorem raw_energy_bound (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ‖ ≤ (‖sqrtOnePhoton hCE h‖ + rawF ell) * ‖(ψ : Carrier)‖ +
      2 * (‖h‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
  have hn := norm_add_le (raw hCE h ell ψ - (rawF ell : ℂ) • (ψ : Carrier))
    ((rawF ell : ℂ) • (ψ : Carrier))
  rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rawF_nonneg ell)] at hn
  calc
    _ ≤ ‖fieldOnFree hCE h ψ‖ + rawF ell * ‖(ψ : Carrier)‖ :=
      hn.trans (add_le_add (raw_centered_norm_le hCE h ell ψ) le_rfl)
    _ ≤ (‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ +
          2 * (‖h‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)))) +
        rawF ell * ‖(ψ : Carrier)‖ :=
      add_le_add (fieldOnFree_energy_bound hCE h ψ) le_rfl
    _ = _ := by ring

theorem raw_vacuum_norm (h : Sector 1) (ell : ℝ) :
    ‖raw hCE h ell (domainVacuum hCE)‖ ≤ ‖sqrtOnePhoton hCE h‖ + rawF ell := by
  have he : energyMoment hCE vacuum = 0 := by
    change energyMoment hCE ((domainVacuum hCE : (freeEnergy hCE).domain) : Carrier) = 0
    rw [energyMoment_eq_inner hCE (domainVacuum hCE), freeEnergy_vacuum,
      inner_zero_right, Complex.zero_re]
  have hb := raw_energy_bound hCE h ell (domainVacuum hCE)
  simpa only [domainVacuum, he, vacuum_norm, mul_one, Real.sqrt_zero, mul_zero,
    add_zero] using hb

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawEnergyControl
