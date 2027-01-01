import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumImageBound

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonRawFamilyHamiltonian
open NativePhotonPhysicalVacuum RecognitionPhysics.Cost.RawContactTail
open scoped BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_kernel_norm_le (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖raw hCE h ell ψ‖ ≤
      (‖sqrtOnePhoton hCE h‖ + rawF ell) * ‖(ψ : Carrier)‖ := by
  by_contra hn
  let d := ‖raw hCE h ell ψ‖ -
    (‖sqrtOnePhoton hCE h‖ + rawF ell) * ‖(ψ : Carrier)‖
  have hd : 0 < d := sub_pos.mpr (lt_of_not_ge hn)
  let b := ‖h‖ ^ 2 * ‖(ψ : Carrier)‖
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  let epsilon := (b + 1) / d
  have hepsilon : 0 < epsilon := div_pos (by linarith) hd
  have he : d * epsilon = b + 1 := by dsimp [epsilon]; field_simp
  have hsmall : b / epsilon < d := (div_lt_iff₀ hepsilon).mpr (by nlinarith)
  have hbound := raw_relative_bound hCE h ell ψ epsilon hepsilon
  rw [hψ, norm_zero, mul_zero, zero_add] at hbound
  have hrearrange :
      (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * ‖(ψ : Carrier)‖ =
      (‖sqrtOnePhoton hCE h‖ + rawF ell) * ‖(ψ : Carrier)‖ + b / epsilon := by
    dsimp [b]
    ring
  rw [hrearrange] at hbound
  dsimp [d] at hsmall
  change b / epsilon < ‖raw hCE h ell ψ‖ -
    (‖sqrtOnePhoton hCE h‖ + rawF ell) * ‖(ψ : Carrier)‖ at hsmall
  linarith

theorem raw_vacuum_norm_le (h : Sector 1) (ell : ℝ) :
    ‖raw hCE h ell (domainVacuum hCE)‖ ≤ ‖sqrtOnePhoton hCE h‖ + rawF ell := by
  simpa only [domainVacuum, vacuum_norm, mul_one] using
    raw_kernel_norm_le hCE h ell (domainVacuum hCE) (freeEnergy_vacuum hCE)

variable {ι : Type*} [Fintype ι]
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

theorem interaction_kernel_norm_le
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖interaction hCE c h ell ψ‖ ≤ fieldLoad hCE c h ell * ‖(ψ : Carrier)‖ := by
  rw [interaction_apply]
  calc
    _ ≤ ∑ i, ‖(c i : ℂ) • raw hCE (h i) (ell i) ψ‖ := norm_sum_le _ _
    _ ≤ ∑ i, |c i| *
        ((‖sqrtOnePhoton hCE (h i)‖ + rawF (ell i)) * ‖(ψ : Carrier)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (raw_kernel_norm_le hCE (h i) (ell i) ψ hψ)
        (abs_nonneg _)
    _ = _ := by simp only [fieldLoad, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

theorem hamiltonian_kernel_norm_le
    (ψ : (freeEnergy hCE).domain) (hψ : freeEnergy hCE ψ = 0) :
    ‖hamiltonian hCE c h ell ψ‖ ≤ fieldLoad hCE c h ell * ‖(ψ : Carrier)‖ := by
  rw [hamiltonian_apply, hψ, zero_add]
  exact interaction_kernel_norm_le hCE c h ell ψ hψ

theorem hamiltonian_vacuum_norm_le :
    ‖hamiltonian hCE c h ell (domainVacuum hCE)‖ ≤ fieldLoad hCE c h ell := by
  simpa only [domainVacuum, vacuum_norm, mul_one] using
    hamiltonian_kernel_norm_le hCE c h ell (domainVacuum hCE) (freeEnergy_vacuum hCE)

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumImageBound
