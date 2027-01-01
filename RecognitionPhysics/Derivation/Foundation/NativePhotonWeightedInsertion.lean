import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationPairing
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoordinateEnergy

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonCreation NativePhotonTensorInsertion
open NativePhotonCoordinateEnergy NativePhotonAnnihilationPairing
open NativePhotonTransverseSector NativePhotonBosonicSector NativePhotonPolarizationTensor
open scoped ENNReal InnerProductSpace

noncomputable section

theorem sqrtOnePhoton_mem {CE : ℝ} (hCE : 0 ≤ CE) (g : NativePhotonPhysicalField.Sector 1) :
    sqrtCoordinateEnergy hCE 1 0 (g : RawSector 1) ∈ physicalSubmodule 1 := by
  constructor
  · intro σ
    have hσ : σ = 1 := Subsingleton.elim _ _
    rw [hσ, permutation_one]
  · apply (mem_transverseSubmodule_iff_ae 1 _).mpr
    filter_upwards [sqrtCoordinateEnergy_ae hCE 1 0 (g : RawSector 1),
      (mem_transverseSubmodule_iff_ae 1 (g : RawSector 1)).mp g.property.2]
      with k hk hg
    intro j p
    rw [hk, divergenceValue_smul, hg j p, mul_zero]

def sqrtOnePhoton {CE : ℝ} (hCE : 0 ≤ CE) :
    NativePhotonPhysicalField.Sector 1 →L[ℂ] NativePhotonPhysicalField.Sector 1 :=
  ((sqrtCoordinateEnergy hCE 1 0).comp (physicalSubmodule 1).subtypeL).codRestrict
    (physicalSubmodule 1) (sqrtOnePhoton_mem hCE)

theorem sqrtOnePhoton_coe {CE : ℝ} (hCE : 0 ≤ CE)
    (g : NativePhotonPhysicalField.Sector 1) :
    (sqrtOnePhoton hCE g : RawSector 1) = sqrtCoordinateEnergy hCE 1 0 (g : RawSector 1) := rfl

theorem insert_sqrtOnePhoton {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : RawSector n) :
    insert n (sqrtOnePhoton hCE g) f =
      sqrtCoordinateEnergy hCE (n + 1) 0 (insert n g f) := by
  have hh : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun _ : Fin 1 => k 0)
      (sectorMeasure (n + 1)) (sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp (measurePreserving_fst.comp (headTail_preserves n))
  have hw := hh.quasiMeasurePreserving.ae
    (sqrtCoordinateEnergy_ae hCE 1 0 (g : RawSector 1))
  apply Lp.ext
  filter_upwards [insert_ae n (sqrtOnePhoton hCE g) f, insert_ae n g f,
    sqrtCoordinateEnergy_ae hCE (n + 1) 0 (insert n g f), hw] with k hi hf hs hw
  rw [hi, hs, hf]
  change polarizationInsert n
    (sqrtCoordinateEnergy hCE 1 0 (g : RawSector 1) (fun _ : Fin 1 => k 0))
    (f (fun i => k i.succ)) = _
  rw [hw]
  simp only [map_smul, ContinuousLinearMap.smul_apply]

theorem annihilateSector_sqrt_inner {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n)
    (v : NativePhotonPhysicalField.Sector (n + 1)) :
    inner ℂ f (annihilateSector n (sqrtOnePhoton hCE g) v) =
      (Real.sqrt (n + 1) : ℂ) * inner ℂ (insert n g f)
        (sqrtCoordinateEnergy hCE (n + 1) 0 (v : RawSector (n + 1))) := by
  rw [annihilateSector_inner, insert_sqrtOnePhoton]
  congr 1
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (sqrtCoordinateEnergy_isSelfAdjoint hCE (n + 1) 0)) _ _

theorem annihilateSector_sqrt_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1)
    (v : NativePhotonPhysicalField.Sector (n + 1)) :
    ‖annihilateSector n (sqrtOnePhoton hCE g) v‖ ≤
      Real.sqrt (n + 1) * ‖g‖ *
        ‖sqrtCoordinateEnergy hCE (n + 1) 0 (v : RawSector (n + 1))‖ := by
  let A := annihilateSector n (sqrtOnePhoton hCE g) v
  let W := sqrtCoordinateEnergy hCE (n + 1) 0 (v : RawSector (n + 1))
  have hs : ‖inner ℂ A A‖ = ‖A‖ ^ 2 :=
    (inner_self_re_eq_norm (𝕜 := ℂ) A).symm.trans (inner_self_eq_norm_sq A)
  have hp := annihilateSector_sqrt_inner hCE n g A v
  have hb : ‖A‖ ^ 2 ≤ (Real.sqrt (n + 1) * ‖g‖ * ‖W‖) * ‖A‖ := by
    calc
      ‖A‖ ^ 2 = ‖inner ℂ A A‖ := hs.symm
      _ = ‖(Real.sqrt (n + 1) : ℂ) * inner ℂ (insert n g A) W‖ := congrArg norm hp
      _ = Real.sqrt (n + 1) * ‖inner ℂ (insert n g A) W‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt (n + 1) * (‖insert n g A‖ * ‖W‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n + 1) * ‖g‖ * ‖W‖) * ‖A‖ := by
        rw [insert_norm]
        change Real.sqrt (n + 1) * (‖g‖ * ‖A‖ * ‖W‖) = _
        ring
  have hk : 0 ≤ Real.sqrt (n + 1) * ‖g‖ * ‖W‖ := by positivity
  change ‖A‖ ≤ Real.sqrt (n + 1) * ‖g‖ * ‖W‖
  nlinarith [norm_nonneg A]

theorem sqrtOnePhoton_square {CE : ℝ} (hCE : 0 ≤ CE)
    (z : NativePhotonPhysicalField.Sector 1) :
    sqrtOnePhoton hCE (sqrtOnePhoton hCE z) = energy hCE 1 z := by
  apply Subtype.ext
  change sqrtCoordinateEnergy hCE 1 0 (sqrtCoordinateEnergy hCE 1 0 (z : RawSector 1)) =
    sectorOperator hCE 1 (z : RawSector 1)
  rw [sqrtCoordinateEnergy_square]
  simpa only [Fin.sum_univ_one] using sum_coordinateEnergy_apply hCE 1 (z : RawSector 1)

theorem sqrtOnePhoton_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : NativePhotonPhysicalField.Sector 1) :
    ‖sqrtOnePhoton hCE z‖ ^ 2 = (inner ℂ z (energy hCE 1 z)).re := by
  simpa only [Nat.zero_add, Nat.cast_one, one_mul] using physical_energy_identity hCE 0 z

theorem annihilateSector_sqrt_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (v : NativePhotonPhysicalField.Sector (n + 1)) :
    ‖annihilateSector n (sqrtOnePhoton hCE g) v‖ ^ 2 ≤
      ‖g‖ ^ 2 * (inner ℂ v (energy hCE (n + 1) v)).re := by
  calc
    ‖annihilateSector n (sqrtOnePhoton hCE g) v‖ ^ 2 ≤
        (Real.sqrt (n + 1) * ‖g‖ *
          ‖sqrtCoordinateEnergy hCE (n + 1) 0 (v : RawSector (n + 1))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (annihilateSector_sqrt_norm_le hCE n g v) 2
    _ = ‖g‖ ^ 2 * (((n + 1 : ℕ) : ℝ) *
        ‖sqrtCoordinateEnergy hCE (n + 1) 0 (v : RawSector (n + 1))‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
      push_cast
      ring
    _ = ‖g‖ ^ 2 * (inner ℂ v (energy hCE (n + 1) v)).re := by
      rw [physical_energy_identity]

theorem source_annihilateSector_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (z : NativePhotonPhysicalField.Sector 1) (v : NativePhotonPhysicalField.Sector (n + 1)) :
    ‖annihilateSector n (energy hCE 1 z) v‖ ^ 2 ≤
      ‖sqrtOnePhoton hCE z‖ ^ 2 * (inner ℂ v (energy hCE (n + 1) v)).re := by
  simpa only [sqrtOnePhoton_square] using
    annihilateSector_sqrt_norm_sq_le hCE n (sqrtOnePhoton hCE z) v

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion
