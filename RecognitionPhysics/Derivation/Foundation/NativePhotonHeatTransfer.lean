import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.Analysis.SpecialFunctions.Exp

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonHeatTransfer

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonMultiplier
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 600000

def weight (CE t : ℝ) (n : ℕ) (k : Fin n → Momentum) : ℝ :=
  Real.exp (-t * sectorEnergy CE n k)

theorem weight_pos (CE t : ℝ) (n : ℕ) (k : Fin n → Momentum) :
    0 < weight CE t n k := Real.exp_pos _

theorem weight_le_one {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (n : ℕ) (k : Fin n → Momentum) : weight CE t n k ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sectorEnergy_nonneg hCE n k)

theorem weight_continuous (CE t : ℝ) (n : ℕ) : Continuous (weight CE t n) :=
  Real.continuous_exp.comp (continuous_const.mul (sectorEnergy_continuous CE n))

theorem weight_permute (CE t : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin n → Momentum) : weight CE t n (k ∘ σ) = weight CE t n k := by
  simp only [weight, sectorEnergy_permute]

theorem weight_add (CE s t : ℝ) (n : ℕ) (k : Fin n → Momentum) :
    weight CE (s + t) n k = weight CE s n k * weight CE t n k := by
  simp only [weight, neg_add, add_mul, Real.exp_add]

def raw {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ) :
    RawSector n →L[ℂ] RawSector n :=
  multiplierOfMemLp (weight CE t n)
    (memLp_top_of_bound (weight_continuous CE t n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_of_pos (weight_pos CE t n k)]
        exact weight_le_one hCE ht n k))

theorem raw_ae {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : RawSector n) : raw hCE ht n f =ᵐ[sectorMeasure n]
      fun k => (weight CE t n k : ℂ) • f k := multiplierOfMemLp_ae _ _ f

theorem raw_norm_le {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : RawSector n) : ‖raw hCE ht n f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [raw_ae hCE ht n f] with k hk
  rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos CE t n k)]
  exact (mul_le_mul_of_nonneg_right (weight_le_one hCE ht n k) (norm_nonneg _)).trans_eq
    (one_mul _)

theorem raw_permutation {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    NativePhotonBosonicSector.permutation n σ (raw hCE ht n f) =
      raw hCE ht n (NativePhotonBosonicSector.permutation n σ f) := by
  have hp : ∀ᵐ k ∂sectorMeasure n, raw hCE ht n f (k ∘ σ) =
      (weight CE t n (k ∘ σ) : ℂ) • f (k ∘ σ) := by
    simpa only [NativePhotonBosonicSector.momentumRelabel_apply] using
      (NativePhotonBosonicSector.momentumRelabel_preserves n σ).quasiMeasurePreserving.ae
        (raw_ae hCE ht n f)
  apply Lp.ext
  filter_upwards [NativePhotonBosonicSector.permutation_ae n σ (raw hCE ht n f), hp,
    raw_ae hCE ht n (NativePhotonBosonicSector.permutation n σ f),
    NativePhotonBosonicSector.permutation_ae n σ f] with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, map_smul, weight_permute]

theorem raw_physical {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : RawSector n) (hf : f ∈ physicalSubmodule n) :
    raw hCE ht n f ∈ physicalSubmodule n := by
  rw [mem_physicalSubmodule] at hf ⊢
  constructor
  · intro σ
    rw [raw_permutation, hf.1 σ]
  · filter_upwards [raw_ae hCE ht n f, hf.2] with k hk hf'
    intro j p
    rw [hk, NativePhotonTransverseSector.divergenceValue_smul, hf' j p, mul_zero]

def sector {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ) :
    Sector n →L[ℂ] Sector n :=
  ((raw hCE ht n).comp (physicalSubmodule n).subtypeL).codRestrict
    (physicalSubmodule n) (fun f => raw_physical hCE ht n f f.property)

theorem sector_ae {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : Sector n) : (sector hCE ht n f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (weight CE t n k : ℂ) • (f : RawSector n) k := raw_ae hCE ht n f

theorem sector_norm_le {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : Sector n) : ‖sector hCE ht n f‖ ≤ ‖f‖ := raw_norm_le hCE ht n f

theorem sector_selfAdjoint {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ) :
    IsSelfAdjoint (sector hCE ht n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  exact (multiplierOfMemLp_isSelfAdjoint _ _).isSymmetric
    (f : RawSector n) (g : RawSector n)

theorem sector_nonneg {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ)
    (f : Sector n) : 0 ≤ (inner ℂ f (sector hCE ht n f)).re :=
  multiplierOfMemLp_nonneg _ _
    (Filter.Eventually.of_forall fun k => (weight_pos CE t n k).le) (f : RawSector n)

theorem sector_zero {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    sector hCE (le_refl 0) n f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [sector_ae hCE (le_refl 0) n f] with k hk
  simpa [weight] using hk

theorem sector_add {CE s t : ℝ} (hCE : 0 ≤ CE) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (n : ℕ) (f : Sector n) :
    sector hCE (add_nonneg hs ht) n f = sector hCE hs n (sector hCE ht n f) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [sector_ae hCE (add_nonneg hs ht) n f,
    sector_ae hCE hs n (sector hCE ht n f), sector_ae hCE ht n f] with k h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, weight_add, Complex.ofReal_mul]

theorem family_mem {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (ψ : Carrier) :
    Memℓp (fun n => sector hCE ht n (ψ n)) 2 := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (sector_norm_le hCE ht n (ψ n))
      (by norm_num))
  exact (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

def value {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (ψ : Carrier) : Carrier :=
  ⟨fun n => sector hCE ht n (ψ n), family_mem hCE ht ψ⟩

@[simp] theorem value_apply {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (ψ : Carrier) (n : ℕ) : value hCE ht ψ n = sector hCE ht n (ψ n) := rfl

theorem value_norm_le {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (ψ : Carrier) :
    ‖value hCE ht ψ‖ ≤ ‖ψ‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  apply Real.rpow_le_rpow (tsum_nonneg fun n => by positivity) _ (by norm_num)
  exact Summable.tsum_le_tsum
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (sector_norm_le hCE ht n (ψ n))
      (by norm_num))
    ((lp.memℓp (value hCE ht ψ)).summable (by norm_num))
    ((lp.memℓp ψ).summable (by norm_num))

def linear {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) : Carrier →ₗ[ℂ] Carrier where
  toFun := value hCE ht
  map_add' ψ φ := lp.ext (funext fun n => map_add (sector hCE ht n) (ψ n) (φ n))
  map_smul' c ψ := lp.ext (funext fun n => map_smul (sector hCE ht n) c (ψ n))

def transfer {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) : Carrier →L[ℂ] Carrier :=
  (linear hCE ht).mkContinuous 1 (fun ψ => by simpa using value_norm_le hCE ht ψ)

@[simp] theorem transfer_apply {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (ψ : Carrier) (n : ℕ) : transfer hCE ht ψ n = sector hCE ht n (ψ n) := rfl

theorem transfer_norm_le {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) :
    ‖transfer hCE ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun ψ => by simpa using value_norm_le hCE ht ψ)

theorem transfer_zero {CE : ℝ} (hCE : 0 ≤ CE) : transfer hCE (le_refl 0) = 1 := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  exact sector_zero hCE n (ψ n)

theorem transfer_add {CE s t : ℝ} (hCE : 0 ≤ CE) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transfer hCE (add_nonneg hs ht) = transfer hCE hs * transfer hCE ht := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  exact sector_add hCE hs ht n (ψ n)

theorem transfer_selfAdjoint {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) :
    IsSelfAdjoint (transfer hCE ht) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  exact (sector_selfAdjoint hCE ht n).isSymmetric (ψ n) (φ n)

theorem transfer_nonneg {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (ψ : Carrier) :
    0 ≤ (inner ℂ ψ (transfer hCE ht ψ)).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner ψ (transfer hCE ht ψ))]
  exact tsum_nonneg fun n => sector_nonneg hCE ht n (ψ n)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonHeatTransfer
