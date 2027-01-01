import RecognitionPhysics.Derivation.Foundation.NativePhotonRawEnergyControl

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumFluctuation

open NativePhotonPhysicalField NativePhotonPhysicalVacuum NativePhotonRawFamily
open NativePhotonWeightedInsertion NativePhotonRawEnergyControl
open NativePhotonAnnihilationEnergy NativePhotonFieldRelativeBound
open RecognitionPhysics.Cost.RawContactTail
open scoped BigOperators InnerProductSpace
set_option autoImplicit false

local instance : NormedSpace ℂ Carrier := inferInstance
local instance : Module ℂ Carrier := (inferInstance : NormedSpace ℂ Carrier).toModule
variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_vacuum_centered_norm (h : Sector 1) (ell : ℝ) :
    ‖raw hCE h ell (domainVacuum hCE) - (rawF ell : ℂ) • vacuum‖ ≤
      ‖sqrtOnePhoton hCE h‖ := by
  have he : energyMoment hCE vacuum = 0 := by
    change energyMoment hCE ((domainVacuum hCE : (freeEnergy hCE).domain) : Carrier) = 0
    rw [energyMoment_eq_inner hCE (domainVacuum hCE), freeEnergy_vacuum,
      inner_zero_right, Complex.zero_re]
  have hb := (raw_centered_norm_le hCE h ell (domainVacuum hCE)).trans
    (fieldOnFree_energy_bound hCE h (domainVacuum hCE))
  simpa only [domainVacuum, he, vacuum_norm, mul_one, Real.sqrt_zero, mul_zero,
    add_zero] using hb

theorem interaction_vacuum_centered {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ) :
    interaction hCE c h ell (domainVacuum hCE) -
      ((∑ i, c i * rawF (ell i) : ℝ) : ℂ) • vacuum =
      ∑ i, (c i : ℂ) •
        (raw hCE (h i) (ell i) (domainVacuum hCE) - (rawF (ell i) : ℂ) • vacuum) := by
  simp only [interaction_apply, smul_sub, Finset.sum_sub_distrib, smul_smul,
    ← Complex.ofReal_mul, ← Finset.sum_smul, ← Complex.ofReal_sum]

theorem interaction_vacuum_centered_norm {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ) :
    ‖interaction hCE c h ell (domainVacuum hCE) -
      ((∑ i, c i * rawF (ell i) : ℝ) : ℂ) • vacuum‖ ≤
      ∑ i, |c i| * ‖sqrtOnePhoton hCE (h i)‖ := by
  rw [interaction_vacuum_centered]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (raw_vacuum_centered_norm hCE (h i) (ell i))
    (abs_nonneg _)

theorem sourceField_vacuum_norm (b : Sector 1) :
    ‖sourceFieldOnFree hCE b (domainVacuum hCE)‖ ≤ ‖energy hCE 1 b‖ := by
  have he : energyMoment hCE vacuum = 0 := by
    change energyMoment hCE ((domainVacuum hCE : (freeEnergy hCE).domain) : Carrier) = 0
    rw [energyMoment_eq_inner hCE (domainVacuum hCE), freeEnergy_vacuum,
      inner_zero_right, Complex.zero_re]
  have hb := sourceFieldOnFree_energy_bound hCE b (domainVacuum hCE)
  simpa only [domainVacuum, he, vacuum_norm, mul_one, Real.sqrt_zero, mul_zero,
    add_zero] using hb

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumFluctuation
