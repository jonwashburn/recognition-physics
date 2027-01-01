import RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization
import Mathlib.Data.Complex.BigOperators

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoordinateEnergy

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonMultiplier NativePhotonBosonicSector NativePhotonSymmetrization
open scoped BigOperators ENNReal

noncomputable section

theorem coordinateFrequency_memLp {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    MemLp (fun k : Fin n → Momentum => frequency CE (k j)) ∞ (sectorMeasure n) := by
  apply memLp_top_of_bound
    ((frequency_continuous CE).comp (continuous_apply j)).aestronglyMeasurable (band CE)
  exact Filter.Eventually.of_forall fun k => by
    change ‖frequency CE (k j)‖ ≤ band CE
    rw [Real.norm_eq_abs, abs_of_nonneg (frequency_nonneg hCE (k j))]
    exact frequency_le_band hCE (k j)

theorem sqrtCoordinateFrequency_memLp {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    MemLp (fun k : Fin n → Momentum => Real.sqrt (frequency CE (k j)))
      ∞ (sectorMeasure n) := by
  apply memLp_top_of_bound
    (Real.continuous_sqrt.comp
      ((frequency_continuous CE).comp (continuous_apply j))).aestronglyMeasurable
    (Real.sqrt (band CE))
  exact Filter.Eventually.of_forall fun k => by
    change ‖Real.sqrt (frequency CE (k j))‖ ≤ Real.sqrt (band CE)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (frequency_le_band hCE (k j))

def coordinateEnergy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    RawSector n →L[ℂ] RawSector n :=
  multiplierOfMemLp (fun k : Fin n → Momentum => frequency CE (k j))
    (coordinateFrequency_memLp hCE n j)

def sqrtCoordinateEnergy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    RawSector n →L[ℂ] RawSector n :=
  multiplierOfMemLp (fun k : Fin n → Momentum => Real.sqrt (frequency CE (k j)))
    (sqrtCoordinateFrequency_memLp hCE n j)

theorem coordinateEnergy_ae {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (j : Fin n) (f : RawSector n) :
    coordinateEnergy hCE n j f =ᵐ[sectorMeasure n]
      fun k => (frequency CE (k j) : ℂ) • f k :=
  multiplierOfMemLp_ae _ (coordinateFrequency_memLp hCE n j) f

theorem sqrtCoordinateEnergy_ae {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (j : Fin n) (f : RawSector n) :
    sqrtCoordinateEnergy hCE n j f =ᵐ[sectorMeasure n]
      fun k => (Real.sqrt (frequency CE (k j)) : ℂ) • f k :=
  multiplierOfMemLp_ae _ (sqrtCoordinateFrequency_memLp hCE n j) f

theorem coordinateEnergy_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    IsSelfAdjoint (coordinateEnergy hCE n j) :=
  multiplierOfMemLp_isSelfAdjoint _ (coordinateFrequency_memLp hCE n j)

theorem sqrtCoordinateEnergy_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (j : Fin n) :
    IsSelfAdjoint (sqrtCoordinateEnergy hCE n j) :=
  multiplierOfMemLp_isSelfAdjoint _ (sqrtCoordinateFrequency_memLp hCE n j)

theorem coordinateEnergy_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (j : Fin n) (f : RawSector n) :
    0 ≤ (inner ℂ f (coordinateEnergy hCE n j f)).re :=
  multiplierOfMemLp_nonneg _ (coordinateFrequency_memLp hCE n j)
    (Filter.Eventually.of_forall fun k => frequency_nonneg hCE (k j)) f

theorem sqrtCoordinateEnergy_square {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (j : Fin n) (f : RawSector n) :
    sqrtCoordinateEnergy hCE n j (sqrtCoordinateEnergy hCE n j f) =
      coordinateEnergy hCE n j f := by
  apply Lp.ext
  filter_upwards [sqrtCoordinateEnergy_ae hCE n j (sqrtCoordinateEnergy hCE n j f),
    sqrtCoordinateEnergy_ae hCE n j f, coordinateEnergy_ae hCE n j f]
    with k h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (frequency_nonneg hCE (k j))]

theorem sqrtCoordinateEnergy_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (j : Fin n) (f : RawSector n) :
    ‖sqrtCoordinateEnergy hCE n j f‖ ^ 2 =
      (inner ℂ f (coordinateEnergy hCE n j f)).re := by
  have hs := (sqrtCoordinateEnergy_isSelfAdjoint hCE n j).isSymmetric
    f (sqrtCoordinateEnergy hCE n j f)
  change inner ℂ (sqrtCoordinateEnergy hCE n j f) (sqrtCoordinateEnergy hCE n j f) =
    inner ℂ f (sqrtCoordinateEnergy hCE n j (sqrtCoordinateEnergy hCE n j f)) at hs
  rw [sqrtCoordinateEnergy_square] at hs
  calc
    ‖sqrtCoordinateEnergy hCE n j f‖ ^ 2 =
        (inner ℂ (sqrtCoordinateEnergy hCE n j f) (sqrtCoordinateEnergy hCE n j f)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (sqrtCoordinateEnergy hCE n j f)).symm
    _ = (inner ℂ f (coordinateEnergy hCE n j f)).re := congrArg Complex.re hs

private theorem raw_sum_ae (n : ℕ) (g : Fin n → RawSector n) (s : Finset (Fin n)) :
    ((∑ j ∈ s, g j) : RawSector n) =ᵐ[sectorMeasure n] fun k => ∑ j ∈ s, g j k := by
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n))
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ s, g i), ih] with k hadd hsum
      exact hadd.trans (congrArg (fun v : Polarization n => g j k + v) hsum)

theorem sum_coordinateEnergy_apply {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : RawSector n) :
    (∑ j : Fin n, coordinateEnergy hCE n j f) = sectorOperator hCE n f := by
  have hc : ∀ᵐ k ∂sectorMeasure n, ∀ j : Fin n,
      coordinateEnergy hCE n j f k = (frequency CE (k j) : ℂ) • f k :=
    ae_all_iff.mpr fun j => coordinateEnergy_ae hCE n j f
  apply Lp.ext
  filter_upwards [raw_sum_ae n (fun j => coordinateEnergy hCE n j f) Finset.univ,
    hc, sectorOperator_ae hCE n f] with k hs hk he
  calc
    (∑ j : Fin n, coordinateEnergy hCE n j f) k =
        ∑ j : Fin n, coordinateEnergy hCE n j f k := hs
    _ = ∑ j : Fin n, (frequency CE (k j) : ℂ) • f k :=
      Finset.sum_congr rfl fun j _ => hk j
    _ = (sectorEnergy CE n k : ℂ) • f k := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      rfl
    _ = sectorOperator hCE n f k := he.symm

theorem sum_coordinateEnergy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    (∑ j : Fin n, coordinateEnergy hCE n j) = sectorOperator hCE n := by
  apply ContinuousLinearMap.ext
  intro f
  simpa only [ContinuousLinearMap.sum_apply] using sum_coordinateEnergy_apply hCE n f

theorem sum_sqrtCoordinateEnergy_norm_sq {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : RawSector n) :
    (∑ j : Fin n, ‖sqrtCoordinateEnergy hCE n j f‖ ^ 2) =
      (inner ℂ f (sectorOperator hCE n f)).re := by
  calc
    (∑ j : Fin n, ‖sqrtCoordinateEnergy hCE n j f‖ ^ 2) =
        ∑ j : Fin n, (inner ℂ f (coordinateEnergy hCE n j f)).re :=
      Finset.sum_congr rfl fun j _ => sqrtCoordinateEnergy_norm_sq hCE n j f
    _ = (inner ℂ f (∑ j : Fin n, coordinateEnergy hCE n j f)).re := by
      rw [inner_sum, Complex.re_sum]
    _ = (inner ℂ f (sectorOperator hCE n f)).re := by rw [sum_coordinateEnergy_apply]

theorem permutation_coordinateEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) (f : RawSector n) :
    permutation n σ (coordinateEnergy hCE n j f) =
      coordinateEnergy hCE n (σ j) (permutation n σ f) := by
  have hp : ∀ᵐ k ∂sectorMeasure n,
      coordinateEnergy hCE n j f (k ∘ σ) =
        (frequency CE ((k ∘ σ) j) : ℂ) • f (k ∘ σ) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae (coordinateEnergy_ae hCE n j f)
  apply Lp.ext
  filter_upwards [permutation_ae n σ (coordinateEnergy hCE n j f), hp,
    coordinateEnergy_ae hCE n (σ j) (permutation n σ f), permutation_ae n σ f]
    with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Function.comp_apply, map_smul]

theorem permutation_sqrtCoordinateEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) (f : RawSector n) :
    permutation n σ (sqrtCoordinateEnergy hCE n j f) =
      sqrtCoordinateEnergy hCE n (σ j) (permutation n σ f) := by
  have hp : ∀ᵐ k ∂sectorMeasure n,
      sqrtCoordinateEnergy hCE n j f (k ∘ σ) =
        (Real.sqrt (frequency CE ((k ∘ σ) j)) : ℂ) • f (k ∘ σ) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae (sqrtCoordinateEnergy_ae hCE n j f)
  apply Lp.ext
  filter_upwards [permutation_ae n σ (sqrtCoordinateEnergy hCE n j f), hp,
    sqrtCoordinateEnergy_ae hCE n (σ j) (permutation n σ f), permutation_ae n σ f]
    with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Function.comp_apply, map_smul]

theorem sqrtCoordinateEnergy_norm_eq_first {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (f : RawSector (n + 1)) (hf : f ∈ symmetricSubmodule (n + 1))
    (j : Fin (n + 1)) :
    ‖sqrtCoordinateEnergy hCE (n + 1) j f‖ = ‖sqrtCoordinateEnergy hCE (n + 1) 0 f‖ := by
  have hfixed : permutation (n + 1) (Equiv.swap 0 j) f = f := hf (Equiv.swap 0 j)
  have hc := permutation_sqrtCoordinateEnergy hCE (n + 1) (Equiv.swap 0 j) 0 f
  rw [Equiv.swap_apply_left, hfixed] at hc
  have hn := congrArg norm hc
  rw [permutation_norm] at hn
  exact hn.symm

theorem symmetric_energy_identity {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (f : RawSector (n + 1)) (hf : f ∈ symmetricSubmodule (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * ‖sqrtCoordinateEnergy hCE (n + 1) 0 f‖ ^ 2 =
      (inner ℂ f (sectorOperator hCE (n + 1) f)).re := by
  calc
    ((n + 1 : ℕ) : ℝ) * ‖sqrtCoordinateEnergy hCE (n + 1) 0 f‖ ^ 2 =
        ∑ j : Fin (n + 1), ‖sqrtCoordinateEnergy hCE (n + 1) j f‖ ^ 2 := by
      symm
      calc
        (∑ j : Fin (n + 1), ‖sqrtCoordinateEnergy hCE (n + 1) j f‖ ^ 2) =
            ∑ _j : Fin (n + 1), ‖sqrtCoordinateEnergy hCE (n + 1) 0 f‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sqrtCoordinateEnergy_norm_eq_first hCE n f hf j]
        _ = ((n + 1 : ℕ) : ℝ) * ‖sqrtCoordinateEnergy hCE (n + 1) 0 f‖ ^ 2 := by simp
    _ = (inner ℂ f (sectorOperator hCE (n + 1) f)).re :=
      sum_sqrtCoordinateEnergy_norm_sq hCE (n + 1) f

theorem physical_energy_identity {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (F : NativePhotonPhysicalField.Sector (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * ‖sqrtCoordinateEnergy hCE (n + 1) 0 (F : RawSector (n + 1))‖ ^ 2 =
      (inner ℂ F (NativePhotonPhysicalField.energy hCE (n + 1) F)).re := by
  change ((n + 1 : ℕ) : ℝ) * ‖sqrtCoordinateEnergy hCE (n + 1) 0 (F : RawSector (n + 1))‖ ^ 2 =
    (inner ℂ (F : RawSector (n + 1)) (sectorOperator hCE (n + 1) (F : RawSector (n + 1)))).re
  exact symmetric_energy_identity hCE n (F : RawSector (n + 1)) F.property.1

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoordinateEnergy
