import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitEdgeProfile

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonTransverseSector NativePhotonWeightedInsertion
open NativePhotonCoordinateEnergy NativePhotonTensorInsertion
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev OneMomentum := Fin 1 → Momentum

def relabel (σ : Equiv.Perm (Fin 3)) : Momentum ≃ᵐ Momentum :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ

theorem relabel_preserves (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (relabel σ) momentumMeasure momentumMeasure :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 => angleMeasure) σ

@[simp] theorem relabel_apply (σ : Equiv.Perm (Fin 3)) (k : Momentum) (a : Fin 3) :
    relabel σ k a = k (σ.symm a) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : Fin 3 => ℝ) k (σ.symm a)
  simpa only [Equiv.apply_symm_apply] using h

theorem latticeSymbol_relabel (σ : Equiv.Perm (Fin 3)) (k : Momentum) :
    latticeSymbol (relabel σ k) = latticeSymbol k := by
  unfold latticeSymbol
  simp_rw [relabel_apply]
  exact congrArg (fun r : ℝ => 2 * r)
    (Equiv.sum_comp σ.symm (fun j : Fin 3 => 1 - Real.cos (k j)))

theorem latticeSymbol_ae_pos : ∀ᵐ k ∂momentumMeasure, 0 < latticeSymbol k := by
  filter_upwards [frequency_ae_pos (CE := 1) (by norm_num)] with k hk
  have hn : latticeSymbol k ≠ 0 := by
    intro hz
    simpa only [frequency, hz, Real.sqrt_zero, zero_div, Real.arsinh_zero,
      mul_zero, lt_self_iff_false] using hk
  exact lt_of_le_of_ne (latticeSymbol_nonneg k) (Ne.symm hn)

def angularShare (a : Fin 3) (k : Momentum) : ℝ :=
  (2 * (1 - Real.cos (k a))) / latticeSymbol k

theorem angularShare_nonneg (a : Fin 3) (k : Momentum) : 0 ≤ angularShare a k :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
    (latticeSymbol_nonneg k)

theorem angularShare_le_one (a : Fin 3) (k : Momentum) : angularShare a k ≤ 1 := by
  have hs := Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) =>
      sub_nonneg.mpr (Real.cos_le_one (k b))) (Finset.mem_univ a)
  apply div_le_one_of_le₀ _ (latticeSymbol_nonneg k)
  unfold latticeSymbol
  linarith

theorem angularShare_integrable (a : Fin 3) : Integrable (angularShare a) momentumMeasure := by
  have hm : Measurable (angularShare a) := by
    unfold angularShare
    exact (measurable_const.mul
      (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_pi_apply a)))).div
      latticeSymbol_continuous.measurable
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun k => by
    rw [Real.norm_eq_abs, abs_of_nonneg (angularShare_nonneg a k)]
    exact angularShare_le_one a k

theorem angularShare_relabel (σ : Equiv.Perm (Fin 3)) (a : Fin 3) (k : Momentum) :
    angularShare a (relabel σ k) = angularShare (σ.symm a) k := by
  unfold angularShare
  rw [latticeSymbol_relabel, relabel_apply]

theorem angularShare_integral_eq (a b : Fin 3) :
    (∫ k, angularShare a k ∂momentumMeasure) =
      ∫ k, angularShare b k ∂momentumMeasure := by
  have h := (relabel_preserves (Equiv.swap a b)).integral_comp' (angularShare a)
  simp only [angularShare_relabel, Equiv.symm_swap, Equiv.swap_apply_left] at h
  exact h.symm

theorem angularShare_sum_ae :
    ∀ᵐ k ∂momentumMeasure, (∑ a : Fin 3, angularShare a k) = 1 := by
  filter_upwards [latticeSymbol_ae_pos] with k hk
  simp only [angularShare, ← Finset.sum_div, ← Finset.mul_sum]
  change latticeSymbol k / latticeSymbol k = 1
  exact div_self (ne_of_gt hk)

theorem angularShare_integral (a : Fin 3) :
    (∫ k, angularShare a k ∂momentumMeasure) = 1 / 3 := by
  have h : (∑ b : Fin 3, ∫ k, angularShare b k ∂momentumMeasure) = 1 := by
    rw [← integral_finset_sum _ (fun b _ => angularShare_integrable b)]
    rw [integral_congr_ae angularShare_sum_ae]
    simp
  have he : (∑ b : Fin 3, ∫ k, angularShare b k ∂momentumMeasure) =
      3 * (∫ k, angularShare a k ∂momentumMeasure) := by
    calc
      _ = ∑ _b : Fin 3, ∫ k, angularShare a k ∂momentumMeasure :=
        Finset.sum_congr rfl (fun b _ => angularShare_integral_eq b a)
      _ = _ := by simp
  rw [he] at h
  linarith

def unitPolarization (a : Fin 3) : Polarization 1 :=
  EuclideanSpace.single (fun _ : Fin 1 => a) (1 : ℂ)

def rowVector (k : OneMomentum) : Polarization 1 :=
  WithLp.toLp 2 (fun p => star (cubicRow 1 0 (p 0) k))

def transverseProjection (k : OneMomentum) : Polarization 1 →L[ℂ] Polarization 1 :=
  (Submodule.span ℂ {rowVector k})ᗮ.starProjection

theorem cubicRow_norm_sq (a : Fin 3) (k : OneMomentum) :
    ‖cubicRow 1 0 a k‖ ^ 2 = 2 * (1 - Real.cos (k 0 a)) := by
  unfold cubicRow
  rw [norm_sub_rev]
  have h := Complex.norm_sub_one_sq_eq_of_norm_eq_one
    (Complex.norm_exp_I_mul_ofReal (k 0 a))
  simpa only [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using h

theorem unitEdge_longitudinal_integral (a : Fin 3) :
    (∫ k : Momentum, ‖cubicRow 1 0 a (fun _ : Fin 1 => k)‖ ^ 2 /
      latticeSymbol k ∂momentumMeasure) = 1 / 3 := by
  simp_rw [cubicRow_norm_sq]
  exact angularShare_integral a

theorem unitEdge_coulomb_integral (aE : ℝ) (a : Fin 3) :
    (aE / 2) * (∫ k : Momentum, ‖cubicRow 1 0 a (fun _ : Fin 1 => k)‖ ^ 2 /
      latticeSymbol k ∂momentumMeasure) = aE / 6 := by
  rw [unitEdge_longitudinal_integral]
  ring

theorem rowVector_norm_sq (k : OneMomentum) :
    ‖rowVector k‖ ^ 2 = latticeSymbol (k 0) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : Fin 1 → Fin 3, ‖star (cubicRow 1 0 (p 0) k)‖ ^ 2) = _
  calc
    _ = ∑ a : Fin 3, ‖star (cubicRow 1 0 a k)‖ ^ 2 :=
      (Equiv.funUnique (Fin 1) (Fin 3)).sum_comp _
    _ = ∑ a : Fin 3, 2 * (1 - Real.cos (k 0 a)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [norm_star, cubicRow_norm_sq]
    _ = latticeSymbol (k 0) := by rw [← Finset.mul_sum]; rfl

theorem rowVector_inner_unit (a : Fin 3) (k : OneMomentum) :
    inner ℂ (rowVector k) (unitPolarization a) = cubicRow 1 0 a k := by
  rw [unitPolarization, EuclideanSpace.inner_single_right]
  change (1 : ℂ) * star (star (cubicRow 1 0 a k)) = _
  simp

private theorem projection_singleton_complement_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v w : E) (hw : ‖w‖ = 1) :
    ‖(Submodule.span ℂ {v})ᗮ.starProjection w‖ ^ 2 =
      1 - ‖inner ℂ v w‖ ^ 2 / ‖v‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection w (Submodule.span ℂ {v})
  rw [hw, one_pow] at h
  have hp : ‖(Submodule.span ℂ {v}).starProjection w‖ ^ 2 =
      ‖inner ℂ v w‖ ^ 2 / ‖v‖ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [Submodule.starProjection_singleton, norm_smul, mul_pow, norm_div,
      div_pow, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖v‖)]
    field_simp [hn]
    <;> ring
  rw [hp] at h
  linarith

theorem transverseProjection_unit_norm_sq (a : Fin 3) (k : OneMomentum) :
    ‖transverseProjection k (unitPolarization a)‖ ^ 2 = 1 - angularShare a (k 0) := by
  have h := projection_singleton_complement_norm_sq (rowVector k) (unitPolarization a)
    (by simp [unitPolarization])
  simpa only [transverseProjection, rowVector_inner_unit, rowVector_norm_sq,
    cubicRow_norm_sq, angularShare] using h

theorem oneMomentum_preserves :
    MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => Momentum))
      (sectorMeasure 1) momentumMeasure :=
  measurePreserving_piUnique (fun _ : Fin 1 => momentumMeasure)

theorem transverseProjection_unit_sq_integrable (a : Fin 3) :
    Integrable (fun k => ‖transverseProjection k (unitPolarization a)‖ ^ 2)
      (sectorMeasure 1) := by
  have h := oneMomentum_preserves.integrable_comp_of_integrable
    ((integrable_const (1 : ℝ)).sub (angularShare_integrable a))
  change Integrable (fun k : OneMomentum => 1 - angularShare a (k 0)) (sectorMeasure 1) at h
  simpa only [transverseProjection_unit_norm_sq] using h

theorem transverseProjection_unit_integral (a : Fin 3) :
    (∫ k, ‖transverseProjection k (unitPolarization a)‖ ^ 2 ∂sectorMeasure 1) = 2 / 3 := by
  simp_rw [transverseProjection_unit_norm_sq]
  have h := oneMomentum_preserves.integral_comp' (fun k => 1 - angularShare a k)
  change (∫ k, 1 - angularShare a (k 0) ∂sectorMeasure 1) = _ at h
  rw [h, integral_sub (integrable_const _) (angularShare_integrable a), angularShare_integral]
  norm_num

def radialWeight (aE CE : ℝ) (k : OneMomentum) : ℝ :=
  Real.sqrt (aE / (2 * CE * Real.sqrt (latticeSymbol (k 0)) *
    Real.sqrt (1 + latticeSymbol (k 0) / 4)))

private theorem scalar_radial_energy_le (a CE l : ℝ) (ha : 0 ≤ a)
    (hCE : 0 < CE) (hl : 0 ≤ l) :
    (2 * CE * Real.arsinh (Real.sqrt l / 2)) *
      (Real.sqrt (a / (2 * CE * Real.sqrt l * Real.sqrt (1 + l / 4)))) ^ 2 ≤ a / 2 := by
  have hr := Real.sqrt_nonneg l
  have hs : 1 ≤ Real.sqrt (1 + l / 4) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + l / 4 by linarith)
    simpa only [Real.sqrt_one] using h
  have has : Real.arsinh (Real.sqrt l / 2) ≤ Real.sqrt l / 2 := by
    have h := Real.self_le_sinh_iff.mpr
      (Real.arsinh_nonneg_iff.mpr (show 0 ≤ Real.sqrt l / 2 by positivity))
    simpa only [Real.sinh_arsinh] using h
  rw [Real.sq_sqrt (div_nonneg ha (by positivity))]
  by_cases hzero : Real.sqrt l = 0
  · simpa only [hzero, zero_div, Real.arsinh_zero, mul_zero, zero_mul, div_zero] using
      (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2))
  have hrpos : 0 < Real.sqrt l := lt_of_le_of_ne hr (Ne.symm hzero)
  have hspos : 0 < Real.sqrt (1 + l / 4) := lt_of_lt_of_le (by norm_num) hs
  have hden : 0 < 2 * CE * Real.sqrt l * Real.sqrt (1 + l / 4) := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  have hprod : Real.arsinh (Real.sqrt l / 2) ≤
      Real.sqrt l / 2 * Real.sqrt (1 + l / 4) := by
    apply has.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.sqrt l / 2 by positivity)
  have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * CE * a by positivity)
  nlinarith

theorem radial_energy_le (aE CE : ℝ) (ha : 0 ≤ aE) (hCE : 0 < CE) (k : OneMomentum) :
    frequency CE (k 0) * radialWeight aE CE k ^ 2 ≤ aE / 2 :=
  scalar_radial_energy_le aE CE (latticeSymbol (k 0)) ha hCE (latticeSymbol_nonneg _)

theorem unitEdge_energy_le {aE CE : ℝ} (ha : 0 ≤ aE) (hCE : 0 < CE)
    (a : Fin 3) (phase : OneMomentum → ℂ)
    (hphase : ∀ k, ‖phase k‖ = 1) (z : NativePhotonPhysicalField.Sector 1)
    (hz : (z : RawSector 1) =ᵐ[sectorMeasure 1] fun k =>
      (Complex.I * (radialWeight aE CE k : ℂ) * phase k) •
        transverseProjection k (unitPolarization a)) :
    ‖sqrtOnePhoton hCE.le z‖ ^ 2 ≤ aE / 3 := by
  let w : RawSector 1 := sqrtCoordinateEnergy hCE.le 1 0 (z : RawSector 1)
  have hint : Integrable (fun k => ‖w k‖ ^ 2) (sectorMeasure 1) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hmajor := (transverseProjection_unit_sq_integrable a).const_mul (aE / 2)
  have hpoint : ∀ᵐ k ∂sectorMeasure 1,
      ‖w k‖ ^ 2 ≤ (aE / 2) * ‖transverseProjection k (unitPolarization a)‖ ^ 2 := by
    filter_upwards [sqrtCoordinateEnergy_ae hCE.le 1 0 (z : RawSector 1), hz] with k hk hzk
    change ‖sqrtCoordinateEnergy hCE.le 1 0 (z : RawSector 1) k‖ ^ 2 ≤ _
    rw [hk, hzk]
    have hw : 0 ≤ radialWeight aE CE k := Real.sqrt_nonneg _
    simp only [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (frequency CE (k 0))),
      abs_of_nonneg hw, hphase, one_mul, mul_one,
      mul_pow, Real.sq_sqrt (frequency_nonneg hCE.le _)]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (radial_energy_le aE CE ha hCE k)
        (sq_nonneg ‖transverseProjection k (unitPolarization a)‖)
  calc
    ‖sqrtOnePhoton hCE.le z‖ ^ 2 = ∫ k, ‖w k‖ ^ 2 ∂sectorMeasure 1 :=
      l2_norm_sq_integral w
    _ ≤ ∫ k, (aE / 2) * ‖transverseProjection k (unitPolarization a)‖ ^ 2 ∂sectorMeasure 1 :=
      integral_mono_ae hint hmajor hpoint
    _ = aE / 3 := by rw [integral_const_mul, transverseProjection_unit_integral]; ring

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitEdgeProfile
