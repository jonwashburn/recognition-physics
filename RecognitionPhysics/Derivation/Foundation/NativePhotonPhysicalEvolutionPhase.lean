import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution

open MeasureTheory Filter
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField
open scoped BigOperators Topology

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

theorem scaled_generator_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (f : Sector n) :
    ((t • generator hCE n) f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (t • ((-Complex.I) * (sectorEnergy CE n k : ℂ))) •
        (f : RawSector n) k := by
  change (t • ((-Complex.I) • (energy hCE n f : RawSector n))) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul t ((-Complex.I) • (energy hCE n f : RawSector n)),
    Lp.coeFn_smul (-Complex.I) (energy hCE n f : RawSector n), energy_ae hCE n f]
    with k ht hi he
  rw [ht, Pi.smul_apply, hi, Pi.smul_apply, he, smul_smul, smul_assoc]

theorem scaled_generator_pow_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (q : ℕ) (f : Sector n) :
    (((t • generator hCE n) ^ q) f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (t • ((-Complex.I) * (sectorEnergy CE n k : ℂ))) ^ q •
        (f : RawSector n) k := by
  induction q with
  | zero =>
      filter_upwards [] with k
      simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul]
  | succ q ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      filter_upwards [scaled_generator_ae hCE n t (((t • generator hCE n) ^ q) f), ih]
        with k h ih
      rw [h, ih, smul_smul]

private theorem raw_sum_ae (n : ℕ) (g : ℕ → RawSector n) (s : Finset ℕ) :
    ⇑(∑ q ∈ s, g q : RawSector n) =ᵐ[sectorMeasure n] fun k => ∑ q ∈ s, g q k := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ q ∈ s, g q), ih] with k h hi
      rw [h, Pi.add_apply, hi]

theorem evolution_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) (f : Sector n) :
    (evolution hCE n t f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => Complex.exp (Complex.I * (-(t * sectorEnergy CE n k) : ℝ)) •
        (f : RawSector n) k := by
  let A := t • generator hCE n
  let z := fun k => t • ((-Complex.I) * (sectorEnergy CE n k : ℂ))
  let J : (Sector n →L[ℂ] Sector n) →L[ℝ] RawSector n :=
    ((physicalSubmodule n).subtypeL.comp (ContinuousLinearMap.apply ℂ (Sector n) f)).restrictScalars ℝ
  let F := fun q : ℕ => J ((q.factorial⁻¹ : ℝ) • A ^ q)
  have hterm (q : ℕ) : F q =ᵐ[sectorMeasure n]
      fun k => ((q.factorial⁻¹ : ℝ) • z k ^ q) • (f : RawSector n) k := by
    change ((q.factorial⁻¹ : ℝ) • (((t • generator hCE n) ^ q) f : RawSector n)) =ᵐ[_] _
    filter_upwards [Lp.coeFn_smul (q.factorial⁻¹ : ℝ)
      ((((t • generator hCE n) ^ q) f) : RawSector n),
      scaled_generator_pow_ae hCE n t q f] with k hs hp
    rw [hs, Pi.smul_apply, hp, smul_assoc]
  have hs : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℝ) • A ^ q)
      (evolution hCE n t) := by
    simpa only [evolution, A, NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  have hL := (J.hasSum hs).tendsto_sum_nat
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hall : ∀ᵐ k ∂sectorMeasure n, ∀ q : ℕ,
      F q k = ((q.factorial⁻¹ : ℝ) • z k ^ q) • (f : RawSector n) k :=
    ae_all_iff.mpr hterm
  have hsum : ∀ᵐ k ∂sectorMeasure n, ∀ N : ℕ,
      (∑ q ∈ Finset.range N, F q) k = ∑ q ∈ Finset.range N, F q k :=
    ae_all_iff.mpr fun N => raw_sum_ae n F (Finset.range N)
  filter_upwards [hae, hall, hsum] with k hk hterm hsum
  have hscalar : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℝ) • z k ^ q)
      (NormedSpace.exp ℝ (z k)) := by
    simpa only [NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (z k)).hasSum
  have hpoint := (hscalar.smul_const ((f : RawSector n) k)).tendsto_sum_nat.comp hns.tendsto_atTop
  have heq : J (evolution hCE n t) k =
      NormedSpace.exp ℝ (z k) • (f : RawSector n) k := by
    apply tendsto_nhds_unique hk
    convert hpoint using 1
    funext N
    change (∑ q ∈ Finset.range (ns N), F q) k = _
    rw [hsum]
    exact Finset.sum_congr rfl fun q _ => hterm q
  have hz : z k = Complex.I * (-(t * sectorEnergy CE n k) : ℝ) := by
    simp only [z, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  change (evolution hCE n t f : RawSector n) k = _ at heq
  simpa only [J, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Submodule.subtypeL_apply, hz,
    NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ, ← Complex.exp_eq_exp_ℂ] using heq

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution
