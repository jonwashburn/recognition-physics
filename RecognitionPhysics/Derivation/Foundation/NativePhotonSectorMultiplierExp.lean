import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSectorMultiplierExp

open MeasureTheory Filter
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField NativePhotonPhysicalField
open NativePhotonPhysicalEvolution
open scoped BigOperators Topology
set_option autoImplicit false

theorem multiplier_pow_ae (n : ℕ) (L : Sector n →L[ℂ] Sector n)
    (rho : (Fin n → Momentum) → ℂ)
    (hL : ∀ f : Sector n, (L f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => rho k • (f : RawSector n) k) (q : ℕ) (f : Sector n) :
    ((L ^ q) f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => rho k ^ q • (f : RawSector n) k := by
  induction q with
  | zero =>
      filter_upwards [] with k
      simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul]
  | succ q ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      filter_upwards [hL ((L ^ q) f), ih] with k h hi
      rw [h, hi, smul_smul]

private theorem raw_sum_ae (n : ℕ) (g : ℕ → RawSector n) (s : Finset ℕ) :
    ⇑(∑ q ∈ s, g q : RawSector n) =ᵐ[sectorMeasure n]
      fun k => ∑ q ∈ s, g q k := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ q ∈ s, g q), ih] with k h hi
      rw [h, Pi.add_apply, hi]

theorem multiplier_exp_ae (n : ℕ) (L : Sector n →L[ℂ] Sector n)
    (rho : (Fin n → Momentum) → ℂ)
    (hL : ∀ f : Sector n, (L f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => rho k • (f : RawSector n) k) (f : Sector n) :
    (NormedSpace.exp ℝ L f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => Complex.exp (rho k) • (f : RawSector n) k := by
  let J : (Sector n →L[ℂ] Sector n) →L[ℝ] RawSector n :=
    ((physicalSubmodule n).subtypeL.comp
      (ContinuousLinearMap.apply ℂ (Sector n) f)).restrictScalars ℝ
  let F := fun q : ℕ => J ((q.factorial⁻¹ : ℝ) • L ^ q)
  have hterm (q : ℕ) : F q =ᵐ[sectorMeasure n]
      fun k => ((q.factorial⁻¹ : ℝ) • rho k ^ q) • (f : RawSector n) k := by
    change ((q.factorial⁻¹ : ℝ) • ((L ^ q) f : RawSector n)) =ᵐ[_] _
    filter_upwards [Lp.coeFn_smul (q.factorial⁻¹ : ℝ) ((L ^ q) f : RawSector n),
      multiplier_pow_ae n L rho hL q f] with k hs hp
    rw [hs, Pi.smul_apply, hp, smul_assoc]
  have hs : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℝ) • L ^ q)
      (NormedSpace.exp ℝ L) := by
    simpa only [NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) L).hasSum
  have hlim := (J.hasSum hs).tendsto_sum_nat
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ k ∂sectorMeasure n, ∀ q : ℕ,
      F q k = ((q.factorial⁻¹ : ℝ) • rho k ^ q) • (f : RawSector n) k :=
    ae_all_iff.mpr hterm
  have hsum : ∀ᵐ k ∂sectorMeasure n, ∀ N : ℕ,
      (∑ q ∈ Finset.range N, F q) k = ∑ q ∈ Finset.range N, F q k :=
    ae_all_iff.mpr fun N => raw_sum_ae n F (Finset.range N)
  filter_upwards [hae, hall, hsum] with k hk hterm hsum
  have hscalar : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℝ) • rho k ^ q)
      (NormedSpace.exp ℝ (rho k)) := by
    simpa only [NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (rho k)).hasSum
  have hpoint := (hscalar.smul_const ((f : RawSector n) k)).tendsto_sum_nat.comp
    hns.tendsto_atTop
  have heq : J (NormedSpace.exp ℝ L) k =
      NormedSpace.exp ℝ (rho k) • (f : RawSector n) k := by
    apply tendsto_nhds_unique hk
    convert hpoint using 1
    funext N
    change (∑ q ∈ Finset.range (ns N), F q) k = _
    rw [hsum]
    exact Finset.sum_congr rfl fun q _ => hterm q
  change (NormedSpace.exp ℝ L f : RawSector n) k = _ at heq
  simpa only [J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    Submodule.subtypeL_apply, NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,
    ← Complex.exp_eq_exp_ℂ] using heq

end RecognitionPhysics.Derivation.Foundation.NativePhotonSectorMultiplierExp
