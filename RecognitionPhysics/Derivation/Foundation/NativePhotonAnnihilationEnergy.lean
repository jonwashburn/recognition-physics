import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy

open NativePhotonPhysicalField NativePhotonPhysicalVacuum NativePhotonCreation
open NativePhotonFockOperators NativePhotonWeightedInsertion
open scoped ENNReal InnerProductSpace

noncomputable section

def HasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) : Prop :=
  Summable (fun n => (inner ℂ (ψ n) (energy hCE n (ψ n))).re)

def energyMoment {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) : ℝ :=
  ∑' n, (inner ℂ (ψ n) (energy hCE n (ψ n))).re

theorem energyMoment_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) :
    0 ≤ energyMoment hCE ψ :=
  tsum_nonneg fun n => energy_nonneg hCE n (ψ n)

theorem freeEnergy_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) : HasFiniteEnergy hCE (ψ : Carrier) := by
  have hs := RCLike.hasSum_re ℂ
    (lp.hasSum_inner (𝕜 := ℂ) (ψ : Carrier) (freeEnergy hCE ψ))
  exact hs.summable

theorem energyMoment_eq_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    energyMoment hCE (ψ : Carrier) = (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re := by
  rw [lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (ψ : Carrier) (freeEnergy hCE ψ))]
  rfl

theorem hasSum_energy_succ {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasSum (fun n => (inner ℂ (ψ (n + 1)) (energy hCE (n + 1) (ψ (n + 1)))).re)
      (energyMoment hCE ψ) := by
  simpa only [Finset.sum_range_one, energy_zero, inner_zero_right, Complex.zero_re,
    sub_zero] using ((hasSum_nat_add_iff' 1).mpr hψ.hasSum)

theorem summable_sqrt_annihilation {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    Summable (fun n => ‖annihilateSector n (sqrtOnePhoton hCE g) (ψ (n + 1))‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => annihilateSector_sqrt_norm_sq_le hCE n g (ψ (n + 1)))
    ((hasSum_energy_succ hCE ψ hψ).summable.mul_left (‖g‖ ^ 2))

theorem finiteEnergy_mem_annihilation {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ψ ∈ (annihilation (sqrtOnePhoton hCE g)).domain := by
  change Memℓp (fun n => annihilateSector n (sqrtOnePhoton hCE g) (ψ (n + 1))) 2
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_sqrt_annihilation hCE g ψ hψ

theorem annihilation_norm_sq_le_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖annihilation (sqrtOnePhoton hCE g) ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩‖ ^ 2 ≤
      ‖g‖ ^ 2 * energyMoment hCE ψ := by
  let η : Carrier := annihilation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩
  change ‖η‖ ^ 2 ≤ ‖g‖ ^ 2 * energyMoment hCE ψ
  apply hasSum_le _ (NativePhotonFockNumberBounds.hasSum_norm_sq η)
    ((hasSum_energy_succ hCE ψ hψ).mul_left (‖g‖ ^ 2))
  intro n
  exact annihilateSector_sqrt_norm_sq_le hCE n g (ψ (n + 1))

theorem finiteEnergy_mem_source_annihilation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ψ ∈ (annihilation (energy hCE 1 z)).domain := by
  simpa only [sqrtOnePhoton_square] using
    finiteEnergy_mem_annihilation hCE (sqrtOnePhoton hCE z) ψ hψ

theorem source_annihilation_norm_sq_le_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖annihilation (energy hCE 1 z) ⟨ψ, finiteEnergy_mem_source_annihilation hCE z ψ hψ⟩‖ ^ 2 ≤
      ‖sqrtOnePhoton hCE z‖ ^ 2 * energyMoment hCE ψ := by
  let η : Carrier := annihilation (energy hCE 1 z)
    ⟨ψ, finiteEnergy_mem_source_annihilation hCE z ψ hψ⟩
  change ‖η‖ ^ 2 ≤ ‖sqrtOnePhoton hCE z‖ ^ 2 * energyMoment hCE ψ
  apply hasSum_le _ (NativePhotonFockNumberBounds.hasSum_norm_sq η)
    ((hasSum_energy_succ hCE ψ hψ).mul_left (‖sqrtOnePhoton hCE z‖ ^ 2))
  intro n
  exact source_annihilateSector_norm_sq_le hCE n z (ψ (n + 1))

theorem source_annihilation_norm_sq_le_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖annihilation (energy hCE 1 z)
      ⟨(ψ : Carrier), finiteEnergy_mem_source_annihilation hCE z ψ
        (freeEnergy_hasFiniteEnergy hCE ψ)⟩‖ ^ 2 ≤
      ‖sqrtOnePhoton hCE z‖ ^ 2 * (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re := by
  rw [← energyMoment_eq_inner]
  exact source_annihilation_norm_sq_le_energy hCE z ψ (freeEnergy_hasFiniteEnergy hCE ψ)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy
