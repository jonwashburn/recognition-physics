import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEvolution
import RecognitionPhysics.Derivation.Foundation.NativePhotonFieldCommutator
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockEvolution

open MeasureTheory
open NativePhotonPhysicalField NativePhotonPhysicalEvolution NativePhotonCreationEvolution
open NativePhotonFieldCommutator NativePhotonFockEnergyBounds NativePhotonAnnihilationEnergy
open NativePhotonFreeField
open scoped ENNReal InnerProductSpace

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

def evolveFamily {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : (n : ℕ) → Sector n) :
    (n : ℕ) → Sector n := fun n => evolution hCE n t (ψ n)

theorem evolveFamily_zero {CE : ℝ} (hCE : 0 ≤ CE) (ψ : (n : ℕ) → Sector n) :
    evolveFamily hCE 0 ψ = ψ := by
  funext n
  simp only [evolveFamily, evolution_zero, ContinuousLinearMap.one_apply]

theorem evolveFamily_add {CE : ℝ} (hCE : 0 ≤ CE) (s t : ℝ)
    (ψ : (n : ℕ) → Sector n) :
    evolveFamily hCE (s + t) ψ = evolveFamily hCE s (evolveFamily hCE t ψ) := by
  funext n
  simp only [evolveFamily, evolution_add, ContinuousLinearMap.mul_apply]

theorem evolveFamily_memℓp {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    Memℓp (evolveFamily hCE t ψ) 2 := by
  apply memℓp_gen
  simpa only [evolveFamily, evolution_norm] using
    (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

def evolve {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) : Carrier :=
  ⟨evolveFamily hCE t ψ, evolveFamily_memℓp hCE t ψ⟩

@[simp] theorem evolve_apply {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) (n : ℕ) :
    evolve hCE t ψ n = evolution hCE n t (ψ n) := rfl

theorem evolve_norm {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    ‖evolve hCE t ψ‖ = ‖ψ‖ := by
  simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    evolve_apply, evolution_norm]

theorem evolve_zero {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) : evolve hCE 0 ψ = ψ :=
  lp.ext (evolveFamily_zero hCE ψ)

theorem evolve_add {CE : ℝ} (hCE : 0 ≤ CE) (s t : ℝ) (ψ : Carrier) :
    evolve hCE (s + t) ψ = evolve hCE s (evolve hCE t ψ) :=
  lp.ext (evolveFamily_add hCE s t ψ)

theorem evolve_neg_left {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    evolve hCE (-t) (evolve hCE t ψ) = ψ := by
  rw [← evolve_add, neg_add_cancel, evolve_zero]

theorem evolve_neg_right {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    evolve hCE t (evolve hCE (-t) ψ) = ψ := by
  rw [← evolve_add, add_neg_cancel, evolve_zero]

def fockEvolution {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) : Carrier ≃ₗᵢ[ℂ] Carrier where
  toFun := evolve hCE t
  invFun := evolve hCE (-t)
  left_inv := evolve_neg_left hCE t
  right_inv := evolve_neg_right hCE t
  map_add' ψ φ := by
    apply lp.ext
    funext n
    exact map_add (evolution hCE n t) (ψ n) (φ n)
  map_smul' c ψ := by
    apply lp.ext
    funext n
    exact map_smul (evolution hCE n t) c (ψ n)
  norm_map' := evolve_norm hCE t

@[simp] theorem fockEvolution_apply {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    fockEvolution hCE t ψ = evolve hCE t ψ := rfl

theorem evolve_inner {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ φ : Carrier) :
    inner ℂ (evolve hCE t ψ) (evolve hCE t φ) = inner ℂ ψ φ :=
  (fockEvolution hCE t).inner_map_map ψ φ

theorem evolve_continuous {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) :
    Continuous (fun t : ℝ => evolve hCE t ψ) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => evolution hCE n t (ψ n)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (evolution_apply_hasDerivAt hCE n t (ψ n)).continuousAt
  have hn (s : ℝ) : Continuous (fun t : ℝ => ‖evolve hCE t ψ - evolve hCE s ψ‖) := by
    have hsum : Continuous (fun t : ℝ =>
        ∑' n, ‖evolution hCE n t (ψ n) - evolution hCE n s (ψ n)‖ ^ 2) := by
      apply continuous_tsum
        (fun n => ((hc n).sub continuous_const).norm.pow 2)
        ((NativePhotonFockNumberBounds.hasSum_norm_sq ψ).summable.mul_left 4)
      intro n t
      have hb : ‖evolution hCE n t (ψ n) - evolution hCE n s (ψ n)‖ ≤ 2 * ‖ψ n‖ := by
        calc
          _ ≤ ‖evolution hCE n t (ψ n)‖ + ‖evolution hCE n s (ψ n)‖ := norm_sub_le _ _
          _ = 2 * ‖ψ n‖ := by rw [evolution_norm, evolution_norm]; ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)
    have he (t : ℝ) : (∑' n, ‖evolution hCE n t (ψ n) - evolution hCE n s (ψ n)‖ ^ 2) =
        ‖evolve hCE t ψ - evolve hCE s ψ‖ ^ 2 := by
      simpa only [lp.coeFn_sub, Pi.sub_apply, evolve_apply] using
        (NativePhotonFockNumberBounds.hasSum_norm_sq (evolve hCE t ψ - evolve hCE s ψ)).tsum_eq
    simpa only [he, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsum.sqrt
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [ContinuousAt, sub_self, norm_zero] using
    (show ContinuousAt (fun t : ℝ => ‖evolve hCE t ψ - evolve hCE s ψ‖) s from
      (hn s).continuousAt)

theorem evolve_finiteSupport {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier)
    (N : ℕ) (hN : ∀ n, N ≤ n → ψ n = 0) :
    ∀ n, N ≤ n → evolve hCE t ψ n = 0 := by
  intro n hn
  simp only [evolve_apply, hN n hn, map_zero]

theorem sector_energy_commute {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) (f : Sector n) :
    evolution hCE n t (energy hCE n f) = energy hCE n (evolution hCE n t f) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [evolution_ae hCE n t (energy hCE n f), energy_ae hCE n f,
    energy_ae hCE n (evolution hCE n t f), evolution_ae hCE n t f] with k he he' hu hu'
  rw [he, he', hu, hu', smul_smul, smul_smul, mul_comm]

theorem sector_energy_inner {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) (f : Sector n) :
    inner ℂ (evolution hCE n t f) (energy hCE n (evolution hCE n t f)) =
      inner ℂ f (energy hCE n f) := by
  rw [← sector_energy_commute, evolution_inner]

theorem evolve_freeEnergy_domain {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (ψ : (freeEnergy hCE).domain) : evolve hCE t (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  rw [freeEnergy_domain]
  apply memℓp_gen
  have hs := ((freeEnergy_domain hCE (ψ : Carrier)).mp ψ.property).summable
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [evolve_apply, ← sector_energy_commute, evolution_norm] using hs

theorem evolve_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    evolve hCE t (freeEnergy hCE ψ) =
      freeEnergy hCE ⟨evolve hCE t (ψ : Carrier), evolve_freeEnergy_domain hCE t ψ⟩ := by
  apply lp.ext
  funext n
  exact sector_energy_commute hCE n t ((ψ : Carrier) n)

theorem evolve_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : HasFiniteEnergy hCE (evolve hCE t ψ) := by
  simpa only [HasFiniteEnergy, evolve_apply, sector_energy_inner] using hψ

theorem evolve_energyMoment {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    energyMoment hCE (evolve hCE t ψ) = energyMoment hCE ψ := by
  simp only [energyMoment, evolve_apply, sector_energy_inner]

theorem evolveFamily_fieldCoordinate {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (g : Sector 1) (ψ : (n : ℕ) → Sector n) :
    evolveFamily hCE t (fieldCoordinate g ψ) =
      fieldCoordinate (evolution hCE 1 t g) (evolveFamily hCE t ψ) := by
  funext n
  cases n with
  | zero => exact annihilateSector_evolution hCE 0 t g (ψ 1)
  | succ n =>
      simp only [evolveFamily, fieldCoordinate, map_add,
        createSector_evolution, annihilateSector_evolution]

theorem fieldCoordinate_heisenberg {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (g : Sector 1) (ψ : (n : ℕ) → Sector n) :
    evolveFamily hCE (-t) (fieldCoordinate g (evolveFamily hCE t ψ)) =
      fieldCoordinate (evolution hCE 1 (-t) g) ψ := by
  rw [evolveFamily_fieldCoordinate, ← evolveFamily_add, neg_add_cancel, evolveFamily_zero]

theorem sourceFieldValue_heisenberg {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    evolve hCE (-t) (sourceFieldValue hCE z (evolve hCE t ψ)
      (evolve_hasFiniteEnergy hCE t ψ hψ)) =
      sourceFieldValue hCE (evolution hCE 1 (-t) z) ψ hψ := by
  apply lp.ext
  have hsource : ⇑(sourceFieldValue hCE z (evolve hCE t ψ)
      (evolve_hasFiniteEnergy hCE t ψ hψ)) =
      fieldCoordinate (energy hCE 1 z) (evolveFamily hCE t ψ) := by
    funext n
    exact sourceFieldValue_coordinate hCE z _ _ n
  change evolveFamily hCE (-t) _ = _
  rw [hsource, fieldCoordinate_heisenberg, sector_energy_commute]
  funext n
  exact (sourceFieldValue_coordinate hCE _ ψ hψ n).symm

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFockEvolution
