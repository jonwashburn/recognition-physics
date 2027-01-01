import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylScalarDerivative
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGenerator
import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteEnergyWeylBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylEnergyOverlap

open NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonExponentialEigenvector NativePhotonFockOperators
open NativePhotonWeylScalarDerivative NativePhotonWeylGenerator
open NativePhotonFiniteSpanEnergy NativePhotonFockEnergyBounds
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonExponentialEnergyDensity NativePhotonCoherentGround Filter
open NativePhotonDispersion NativePhotonCoordinateEnergy NativePhotonFreeField MeasureTheory
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace BigOperators Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def spanCreation (h : Sector 1) : exponentialSpan →ₗ[ℂ] Carrier :=
  (creation h).toFun.comp (Submodule.inclusion (exponentialSpan_le_creation h))
def spanAnnihilation (h : Sector 1) : exponentialSpan →ₗ[ℂ] Carrier :=
  (annihilation h).toFun.comp (Submodule.inclusion (exponentialSpan_le_annihilation h))

theorem exponential_creation_inner_left (h f g : Sector 1) :
    inner ℂ (creation h ⟨exponentialVector f, exponentialVector_mem_creation f h⟩)
      (exponentialVector g) =
      inner ℂ h g * inner ℂ (exponentialVector f) (exponentialVector g) := by
  simpa only [map_mul, inner_conj_symm] using
    congrArg (starRingEnd ℂ) (exponential_creation_inner h g f)

theorem exponential_weak_commutator (h z f g : Sector 1) :
    inner ℂ (spanCreation h (spanVector f)) (fullWeyl z (exponentialVector g)) -
      inner ℂ (exponentialVector f) (fullWeyl z (spanAnnihilation h (spanVector g))) =
      inner ℂ h z * inner ℂ (exponentialVector f) (fullWeyl z (exponentialVector g)) := by
  change inner ℂ (creation h ⟨exponentialVector f, _⟩)
      (fullWeyl z (exponentialVector g)) -
    inner ℂ (exponentialVector f)
      (fullWeyl z (annihilation h ⟨exponentialVector g, _⟩)) = _
  rw [annihilation_exponentialVector, map_smul]
  simp only [fullWeyl_generator, inner_smul_right,
    exponential_creation_inner_left, inner_add_right]
  ring

theorem exponentialSpan_weak_commutator (h z : Sector 1) (ψ φ : exponentialSpan) :
    inner ℂ (spanCreation h ψ) (fullWeyl z (φ : Carrier)) -
      inner ℂ (ψ : Carrier) (fullWeyl z (spanAnnihilation h φ)) =
      inner ℂ h z * inner ℂ (ψ : Carrier) (fullWeyl z (φ : Carrier)) := by
  classical
  obtain ⟨a, ha⟩ := ψ.property
  obtain ⟨b, hb⟩ := φ.property
  have heq (u : exponentialSpan) (c : Coefficients) (hc : synthesis c = (u : Carrier)) :
      u = Finsupp.linearCombination ℂ spanVector c := by
    apply Subtype.ext
    simpa only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, Submodule.coe_smul, spanVector] using hc.symm
  rw [heq ψ a ha, heq φ b hb]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
    Submodule.coe_smul, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  have hk := exponential_weak_commutator h z g f
  change _ = _
  have hr := congrArg (fun w : ℂ => (starRingEnd ℂ) (a g) * (b f * w)) hk
  convert hr using 1 <;> simp only [spanVector] <;> ring

private theorem span_finiteEnergy {CE : ℝ} (hCE : 0 ≤ CE) (ψ : exponentialSpan) :
    HasFiniteEnergy hCE (ψ : Carrier) :=
  freeEnergy_hasFiniteEnergy hCE ⟨(ψ : Carrier), exponentialSpan_mem_freeEnergy hCE ψ⟩

theorem spanCreation_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : exponentialSpan) :
    ‖spanCreation (sqrtOnePhoton hCE g) ψ‖ ≤
      ‖sqrtOnePhoton hCE g‖ * ‖(ψ : Carrier)‖ +
        ‖g‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)) := by
  have h := creation_norm_sq_le_energy hCE g (ψ : Carrier) (span_finiteEnergy hCE ψ)
  change ‖spanCreation (sqrtOnePhoton hCE g) ψ‖ ^ 2 ≤ _ at h
  have hE := Real.sq_sqrt (energyMoment_nonneg hCE (ψ : Carrier))
  have hcross := mul_nonneg
    (mul_nonneg (norm_nonneg (sqrtOnePhoton hCE g)) (norm_nonneg (ψ : Carrier)))
    (mul_nonneg (norm_nonneg g) (Real.sqrt_nonneg (energyMoment hCE (ψ : Carrier))))
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  nlinarith

theorem spanAnnihilation_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : exponentialSpan) :
    ‖spanAnnihilation (sqrtOnePhoton hCE g) ψ‖ ≤
      ‖g‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)) := by
  have h := annihilation_norm_sq_le_energy hCE g (ψ : Carrier) (span_finiteEnergy hCE ψ)
  change ‖spanAnnihilation (sqrtOnePhoton hCE g) ψ‖ ^ 2 ≤ _ at h
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← Real.sq_sqrt (energyMoment_nonneg hCE (ψ : Carrier))] at h
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

theorem exponentialSpan_weyl_energy_overlap {CE : ℝ} (hCE : 0 ≤ CE)
    (g z : Sector 1) (ψ φ : exponentialSpan) :
    ‖inner ℂ (sqrtOnePhoton hCE g) z‖ *
        ‖inner ℂ (ψ : Carrier) (fullWeyl z (φ : Carrier))‖ ≤
      (‖sqrtOnePhoton hCE g‖ * ‖(ψ : Carrier)‖ +
        ‖g‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) * ‖(φ : Carrier)‖ +
      ‖(ψ : Carrier)‖ * (‖g‖ * Real.sqrt (energyMoment hCE (φ : Carrier))) := by
  have hi := exponentialSpan_weak_commutator (sqrtOnePhoton hCE g) z ψ φ
  rw [← norm_mul, ← hi]
  calc
    _ ≤ ‖inner ℂ (spanCreation (sqrtOnePhoton hCE g) ψ)
        (fullWeyl z (φ : Carrier))‖ +
      ‖inner ℂ (ψ : Carrier) (fullWeyl z (spanAnnihilation (sqrtOnePhoton hCE g) φ))‖ :=
      norm_sub_le _ _
    _ ≤ ‖spanCreation (sqrtOnePhoton hCE g) ψ‖ * ‖(φ : Carrier)‖ +
      ‖(ψ : Carrier)‖ * ‖spanAnnihilation (sqrtOnePhoton hCE g) φ‖ := by
      have hc := norm_inner_le_norm (𝕜 := ℂ) (spanCreation (sqrtOnePhoton hCE g) ψ)
        (fullWeyl z (φ : Carrier))
      have ha := norm_inner_le_norm (𝕜 := ℂ) (ψ : Carrier)
        (fullWeyl z (spanAnnihilation (sqrtOnePhoton hCE g) φ))
      rw [(fullWeyl z).norm_map] at hc ha
      exact _root_.add_le_add hc ha
    _ ≤ _ := _root_.add_le_add
      (mul_le_mul_of_nonneg_right (spanCreation_norm_le hCE g ψ) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (spanAnnihilation_norm_le hCE g φ) (norm_nonneg _))

theorem finiteEnergy_weyl_energy_overlap {CE : ℝ} (hCE : 0 ≤ CE)
    (g z : Sector 1) (ψ φ : Carrier)
    (hψ : HasFiniteEnergy hCE ψ) (hφ : HasFiniteEnergy hCE φ) :
    ‖inner ℂ (sqrtOnePhoton hCE g) z‖ * ‖inner ℂ ψ (fullWeyl z φ)‖ ≤
      (‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
        ‖g‖ * Real.sqrt (energyMoment hCE ψ)) * ‖φ‖ +
      ‖ψ‖ * (‖g‖ * Real.sqrt (energyMoment hCE φ)) := by
  obtain ⟨u, hu, hEu⟩ := actual_exponential_energy_approximants hCE ψ hψ
  obtain ⟨v, hv, hEv⟩ := actual_exponential_energy_approximants hCE φ hφ
  have hw := ((fullWeyl z).continuous.tendsto φ).comp hv
  have hleft := ((hu.inner (𝕜 := ℂ) hw).norm).const_mul
    ‖inner ℂ (sqrtOnePhoton hCE g) z‖
  have hright :=
    (((hu.norm.const_mul ‖sqrtOnePhoton hCE g‖).add
      (hEu.sqrt.const_mul ‖g‖)).mul hv.norm).add
      (hu.norm.mul (hEv.sqrt.const_mul ‖g‖))
  exact le_of_tendsto_of_tendsto' hleft hright
    (fun k => exponentialSpan_weyl_energy_overlap hCE g z (u k) (v k))

theorem finiteEnergy_weyl_self_energy_overlap {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ φ : Carrier)
    (hψ : HasFiniteEnergy hCE ψ) (hφ : HasFiniteEnergy hCE φ) :
    ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖inner ℂ ψ (fullWeyl z φ)‖ ≤
      (‖energy hCE 1 z‖ * ‖ψ‖ +
        ‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE ψ)) * ‖φ‖ +
      ‖ψ‖ * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE φ)) := by
  have h := finiteEnergy_weyl_energy_overlap hCE (sqrtOnePhoton hCE z) z ψ φ hψ hφ
  rw [sqrtOnePhoton_square, energy_inner_self, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  exact h

theorem sqrtOnePhoton_norm_le_band {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    ‖sqrtOnePhoton hCE z‖ ≤ Real.sqrt (band CE) * ‖z‖ := by
  change ‖sqrtCoordinateEnergy hCE 1 0 (z : RawSector 1)‖ ≤
    Real.sqrt (band CE) * ‖(z : RawSector 1)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sqrtCoordinateEnergy_ae hCE 1 0 (z : RawSector 1)] with k hk
  rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (frequency_le_band hCE (k 0))) (norm_nonneg _)

theorem onePhotonEnergy_norm_le_band {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    ‖energy hCE 1 z‖ ≤ Real.sqrt (band CE) * ‖sqrtOnePhoton hCE z‖ := by
  simpa only [sqrtOnePhoton_square] using
    sqrtOnePhoton_norm_le_band hCE (sqrtOnePhoton hCE z)

theorem finiteEnergy_weyl_overlap_mul_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ φ : Carrier)
    (hψ : HasFiniteEnergy hCE ψ) (hφ : HasFiniteEnergy hCE φ) :
    ‖sqrtOnePhoton hCE z‖ * ‖inner ℂ ψ (fullWeyl z φ)‖ ≤
      Real.sqrt (band CE) * ‖ψ‖ * ‖φ‖ +
        Real.sqrt (energyMoment hCE ψ) * ‖φ‖ +
        ‖ψ‖ * Real.sqrt (energyMoment hCE φ) := by
  by_cases hz : ‖sqrtOnePhoton hCE z‖ = 0
  · rw [hz, zero_mul]
    positivity
  have hzpos : 0 < ‖sqrtOnePhoton hCE z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have h := finiteEnergy_weyl_self_energy_overlap hCE z ψ φ hψ hφ
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (onePhotonEnergy_norm_le_band hCE z)
      (norm_nonneg ψ)) (norm_nonneg φ)
  apply (mul_le_mul_iff_right₀ hzpos).mp
  nlinarith

theorem finiteEnergy_weyl_overlap_ball {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ φ : Carrier)
    (hψ : HasFiniteEnergy hCE ψ) (hφ : HasFiniteEnergy hCE φ)
    (hnψ : ‖ψ‖ = 1) (hnφ : ‖φ‖ = 1) {M : ℝ}
    (hMψ : energyMoment hCE ψ ≤ M) (hMφ : energyMoment hCE φ ≤ M) :
    ‖sqrtOnePhoton hCE z‖ * ‖inner ℂ ψ (fullWeyl z φ)‖ ≤
      Real.sqrt (band CE) + 2 * Real.sqrt M := by
  have h := finiteEnergy_weyl_overlap_mul_le hCE z ψ φ hψ hφ
  rw [hnψ, hnφ, mul_one, mul_one, mul_one, one_mul] at h
  linarith [Real.sqrt_le_sqrt hMψ, Real.sqrt_le_sqrt hMφ]

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylEnergyOverlap
end
