import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceForm

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonCreation NativePhotonFockOperators
open NativePhotonWeightedInsertion NativePhotonCreationEnergy
open NativePhotonAnnihilationEnergy NativePhotonFockNumberBounds
open scoped ENNReal InnerProductSpace

noncomputable section

theorem hasSum_creation_energy_majorant {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasSum (fun n => ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ n‖ ^ 2 +
        ‖g‖ ^ 2 * (inner ℂ (ψ n) (energy hCE n (ψ n))).re)
      (‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 + ‖g‖ ^ 2 * energyMoment hCE ψ) := by
  exact ((hasSum_norm_sq ψ).mul_left (‖sqrtOnePhoton hCE g‖ ^ 2)).add
    (hψ.hasSum.mul_left (‖g‖ ^ 2))

theorem summable_sqrt_creation {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    Summable (fun n => ‖createSector n (sqrtOnePhoton hCE g) (ψ n)‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => createSector_sqrt_norm_sq_le hCE n g (ψ n))
    (hasSum_creation_energy_majorant hCE g ψ hψ).summable

theorem finiteEnergy_mem_creation {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ψ ∈ (creation (sqrtOnePhoton hCE g)).domain := by
  change Memℓp (NativePhotonFockShift.raiseFamily
    (fun n => createSector n (sqrtOnePhoton hCE g)) ψ) 2
  have hs : Summable (fun n => ‖NativePhotonFockShift.raiseFamily
      (fun m => createSector m (sqrtOnePhoton hCE g)) ψ n‖ ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    exact summable_sqrt_creation hCE g ψ hψ
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

theorem creation_norm_sq_le_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖creation (sqrtOnePhoton hCE g) ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩‖ ^ 2 ≤
      ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 + ‖g‖ ^ 2 * energyMoment hCE ψ := by
  let η : Carrier := creation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩
  have hzero : η 0 = 0 := rfl
  have hs : HasSum (fun n => ‖η (n + 1)‖ ^ 2) (‖η‖ ^ 2) := by
    simpa only [Finset.sum_range_one, hzero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero] using
      ((hasSum_nat_add_iff' 1).mpr (hasSum_norm_sq η))
  change ‖η‖ ^ 2 ≤ ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 +
    ‖g‖ ^ 2 * energyMoment hCE ψ
  apply hasSum_le _ hs (hasSum_creation_energy_majorant hCE g ψ hψ)
  intro n
  exact createSector_sqrt_norm_sq_le hCE n g (ψ n)

theorem finiteEnergy_mem_source_creation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ψ ∈ (creation (energy hCE 1 z)).domain := by
  simpa only [sqrtOnePhoton_square] using
    finiteEnergy_mem_creation hCE (sqrtOnePhoton hCE z) ψ hψ

theorem source_creation_norm_sq_le_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖creation (energy hCE 1 z) ⟨ψ, finiteEnergy_mem_source_creation hCE z ψ hψ⟩‖ ^ 2 ≤
      ‖energy hCE 1 z‖ ^ 2 * ‖ψ‖ ^ 2 +
        ‖sqrtOnePhoton hCE z‖ ^ 2 * energyMoment hCE ψ := by
  let η : Carrier := creation (energy hCE 1 z)
    ⟨ψ, finiteEnergy_mem_source_creation hCE z ψ hψ⟩
  have hzero : η 0 = 0 := rfl
  have hs : HasSum (fun n => ‖η (n + 1)‖ ^ 2) (‖η‖ ^ 2) := by
    simpa only [Finset.sum_range_one, hzero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero] using
      ((hasSum_nat_add_iff' 1).mpr (hasSum_norm_sq η))
  have hb := hasSum_creation_energy_majorant hCE (sqrtOnePhoton hCE z) ψ hψ
  simp only [sqrtOnePhoton_square] at hb
  change ‖η‖ ^ 2 ≤ ‖energy hCE 1 z‖ ^ 2 * ‖ψ‖ ^ 2 +
    ‖sqrtOnePhoton hCE z‖ ^ 2 * energyMoment hCE ψ
  apply hasSum_le _ hs hb
  intro n
  simpa only [sqrtOnePhoton_square] using
    createSector_sqrt_norm_sq_le hCE n (sqrtOnePhoton hCE z) (ψ n)

theorem source_creation_norm_sq_le_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖creation (energy hCE 1 z)
      ⟨(ψ : Carrier), finiteEnergy_mem_source_creation hCE z ψ
        (freeEnergy_hasFiniteEnergy hCE ψ)⟩‖ ^ 2 ≤
      ‖energy hCE 1 z‖ ^ 2 * ‖(ψ : Carrier)‖ ^ 2 +
        ‖sqrtOnePhoton hCE z‖ ^ 2 * (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re := by
  rw [← energyMoment_eq_inner]
  exact source_creation_norm_sq_le_energy hCE z ψ (freeEnergy_hasFiniteEnergy hCE ψ)

def fieldValue {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : Carrier :=
  creation (sqrtOnePhoton hCE g) ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩ +
    annihilation (sqrtOnePhoton hCE g) ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩

theorem fieldValue_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖fieldValue hCE g ψ hψ‖ ^ 2 ≤
      2 * (‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2) +
        4 * (‖g‖ ^ 2 * energyMoment hCE ψ) := by
  let C : Carrier := creation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩
  let A : Carrier := annihilation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩
  have hc := creation_norm_sq_le_energy hCE g ψ hψ
  have ha := annihilation_norm_sq_le_energy hCE g ψ hψ
  change ‖C‖ ^ 2 ≤ ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 +
    ‖g‖ ^ 2 * energyMoment hCE ψ at hc
  change ‖A‖ ^ 2 ≤ ‖g‖ ^ 2 * energyMoment hCE ψ at ha
  change ‖C + A‖ ^ 2 ≤ _
  have ht := pow_le_pow_left₀ (norm_nonneg (C + A)) (norm_add_le C A) 2
  nlinarith [sq_nonneg (‖C‖ - ‖A‖)]

theorem fieldValue_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖fieldValue hCE g ψ hψ‖ ≤ ‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
      2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ)) := by
  let C : Carrier := creation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩
  let A : Carrier := annihilation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩
  let a : ℝ := ‖sqrtOnePhoton hCE g‖ * ‖ψ‖
  let b : ℝ := ‖g‖ * Real.sqrt (energyMoment hCE ψ)
  have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ha2 : a ^ 2 = ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow]
  have hb2 : b ^ 2 = ‖g‖ ^ 2 * energyMoment hCE ψ := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (energyMoment_nonneg hCE ψ)]
  have hc := creation_norm_sq_le_energy hCE g ψ hψ
  have hh := annihilation_norm_sq_le_energy hCE g ψ hψ
  change ‖C‖ ^ 2 ≤ ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 +
    ‖g‖ ^ 2 * energyMoment hCE ψ at hc
  change ‖A‖ ^ 2 ≤ ‖g‖ ^ 2 * energyMoment hCE ψ at hh
  rw [← ha2, ← hb2] at hc
  rw [← hb2] at hh
  have hc' : ‖C‖ ≤ a + b := by
    apply nonneg_le_nonneg_of_sq_le_sq (add_nonneg ha0 hb0)
    nlinarith [mul_nonneg ha0 hb0]
  have hh' : ‖A‖ ≤ b :=
    nonneg_le_nonneg_of_sq_le_sq hb0 (by simpa only [pow_two] using hh)
  change ‖C + A‖ ≤ a + 2 * b
  calc
    ‖C + A‖ ≤ ‖C‖ + ‖A‖ := norm_add_le C A
    _ ≤ (a + b) + b := add_le_add hc' hh'
    _ = a + 2 * b := by ring

def sourceFieldValue {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : Carrier :=
  creation (energy hCE 1 z) ⟨ψ, finiteEnergy_mem_source_creation hCE z ψ hψ⟩ +
    annihilation (energy hCE 1 z) ⟨ψ, finiteEnergy_mem_source_annihilation hCE z ψ hψ⟩

theorem sourceFieldValue_eq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    sourceFieldValue hCE z ψ hψ = fieldValue hCE (sqrtOnePhoton hCE z) ψ hψ := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
      change 0 + annihilateSector 0 (energy hCE 1 z) (ψ 1) =
        0 + annihilateSector 0 (sqrtOnePhoton hCE (sqrtOnePhoton hCE z)) (ψ 1)
      rw [sqrtOnePhoton_square]
  | succ n =>
      change createSector n (energy hCE 1 z) (ψ n) +
          annihilateSector (n + 1) (energy hCE 1 z) (ψ (n + 1 + 1)) =
        createSector n (sqrtOnePhoton hCE (sqrtOnePhoton hCE z)) (ψ n) +
          annihilateSector (n + 1) (sqrtOnePhoton hCE (sqrtOnePhoton hCE z)) (ψ (n + 1 + 1))
      rw [sqrtOnePhoton_square]

theorem sourceFieldValue_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖sourceFieldValue hCE z ψ hψ‖ ^ 2 ≤ 2 * (‖energy hCE 1 z‖ ^ 2 * ‖ψ‖ ^ 2) +
      4 * (‖sqrtOnePhoton hCE z‖ ^ 2 * energyMoment hCE ψ) := by
  rw [sourceFieldValue_eq]
  simpa only [sqrtOnePhoton_square] using fieldValue_norm_sq_le hCE (sqrtOnePhoton hCE z) ψ hψ

theorem sourceFieldValue_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖sourceFieldValue hCE z ψ hψ‖ ≤ ‖energy hCE 1 z‖ * ‖ψ‖ +
      2 * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE ψ)) := by
  rw [sourceFieldValue_eq]
  simpa only [sqrtOnePhoton_square] using fieldValue_norm_le hCE (sqrtOnePhoton hCE z) ψ hψ

theorem sourceFieldValue_re_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    (inner ℂ ψ (sourceFieldValue hCE z ψ hψ)).re =
      2 * NativePhotonSourceForm.sourcePairing hCE z ψ hψ := by
  unfold sourceFieldValue NativePhotonSourceForm.sourcePairing NativePhotonSourceForm.sourceValue
  exact NativePhotonSourceForm.field_re_inner_eq_twice (energy hCE 1 z) ψ
    (finiteEnergy_mem_source_creation hCE z ψ hψ)
    (finiteEnergy_mem_source_annihilation hCE z ψ hψ)

theorem sourceFieldValue_compensated_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    0 ≤ energyMoment hCE ψ + q * (inner ℂ ψ (sourceFieldValue hCE z ψ hψ)).re +
      q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h := NativePhotonSourceForm.compensatedEnergy_nonneg hCE z q ψ hψ
  unfold NativePhotonSourceForm.compensatedEnergy at h
  rw [sourceFieldValue_re_inner]
  nlinarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds
