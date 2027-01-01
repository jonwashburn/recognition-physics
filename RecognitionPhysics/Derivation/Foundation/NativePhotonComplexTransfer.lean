import RecognitionPhysics.Derivation.Foundation.NativePhotonFockGenerator
import RecognitionPhysics.Derivation.Foundation.NativePhotonHeatTransfer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonComplexTransfer

open MeasureTheory Filter
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonPhysicalEvolution
open NativePhotonFockEvolution NativePhotonGraphCore NativePhotonFockGenerator
open scoped BigOperators Topology ENNReal

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

def sector {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (z : ℂ) :
    Sector n →L[ℂ] Sector n := NormedSpace.exp ℂ ((-z) • energy hCE n)

theorem scaled_energy_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (z : ℂ)
    (f : Sector n) :
    (((-z) • energy hCE n) f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (-z * (sectorEnergy CE n k : ℂ)) •
        (f : RawSector n) k := by
  change ((-z) • (energy hCE n f : RawSector n)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (-z) (energy hCE n f : RawSector n),
    energy_ae hCE n f] with k hs he
  rw [hs, Pi.smul_apply, he, smul_smul]

theorem scaled_energy_pow_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (z : ℂ)
    (q : ℕ) (f : Sector n) :
    ((((-z) • energy hCE n) ^ q) f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (-z * (sectorEnergy CE n k : ℂ)) ^ q •
        (f : RawSector n) k := by
  induction q with
  | zero =>
      filter_upwards [] with k
      simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul]
  | succ q ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      filter_upwards [scaled_energy_ae hCE n z ((((-z) • energy hCE n) ^ q) f), ih]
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

theorem sector_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (z : ℂ) (f : Sector n) :
    (sector hCE n z f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => Complex.exp (-z * (sectorEnergy CE n k : ℂ)) •
        (f : RawSector n) k := by
  let A := (-z) • energy hCE n
  let w := fun k => -z * (sectorEnergy CE n k : ℂ)
  let J : (Sector n →L[ℂ] Sector n) →L[ℂ] RawSector n :=
    (physicalSubmodule n).subtypeL.comp (ContinuousLinearMap.apply ℂ (Sector n) f)
  let F := fun q : ℕ => J ((q.factorial⁻¹ : ℂ) • A ^ q)
  have hterm (q : ℕ) : F q =ᵐ[sectorMeasure n]
      fun k => ((q.factorial⁻¹ : ℂ) • w k ^ q) • (f : RawSector n) k := by
    change ((q.factorial⁻¹ : ℂ) • ((((-z) • energy hCE n) ^ q) f : RawSector n)) =ᵐ[_] _
    filter_upwards [Lp.coeFn_smul (q.factorial⁻¹ : ℂ)
      (((((-z) • energy hCE n) ^ q) f) : RawSector n),
      scaled_energy_pow_ae hCE n z q f] with k hs hp
    rw [hs, Pi.smul_apply, hp, smul_assoc]
  have hs : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℂ) • A ^ q)
      (sector hCE n z) := by
    simpa only [sector, A, NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hL := (J.hasSum hs).tendsto_sum_nat
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hall : ∀ᵐ k ∂sectorMeasure n, ∀ q : ℕ,
      F q k = ((q.factorial⁻¹ : ℂ) • w k ^ q) • (f : RawSector n) k :=
    ae_all_iff.mpr hterm
  have hsum : ∀ᵐ k ∂sectorMeasure n, ∀ N : ℕ,
      (∑ q ∈ Finset.range N, F q) k = ∑ q ∈ Finset.range N, F q k :=
    ae_all_iff.mpr fun N => raw_sum_ae n F (Finset.range N)
  filter_upwards [hae, hall, hsum] with k hk hterm hsum
  have hscalar : HasSum (fun q : ℕ => (q.factorial⁻¹ : ℂ) • w k ^ q)
      (NormedSpace.exp ℂ (w k)) := by
    simpa only [NormedSpace.exp_eq_tsum] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (w k)).hasSum
  have hpoint := (hscalar.smul_const ((f : RawSector n) k)).tendsto_sum_nat.comp hns.tendsto_atTop
  have heq : J (sector hCE n z) k =
      NormedSpace.exp ℂ (w k) • (f : RawSector n) k := by
    apply tendsto_nhds_unique hk
    convert hpoint using 1
    funext N
    change (∑ q ∈ Finset.range (ns N), F q) k = _
    rw [hsum]
    exact Finset.sum_congr rfl fun q _ => hterm q
  change (sector hCE n z f : RawSector n) k = _ at heq
  simpa only [J, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Submodule.subtypeL_apply, w,
    ← Complex.exp_eq_exp_ℂ] using heq

theorem sector_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) {z : ℂ}
    (hz : 0 ≤ z.re) (f : Sector n) : ‖sector hCE n z f‖ ≤ ‖f‖ := by
  change ‖(sector hCE n z f : RawSector n)‖ ≤ ‖(f : RawSector n)‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [sector_ae hCE n z f] with k hk
  rw [hk, norm_smul, Complex.norm_exp]
  have he : (-z * (sectorEnergy CE n k : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz)
      (sectorEnergy_nonneg hCE n k)
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr he)
    (norm_nonneg _)).trans_eq (one_mul _)

theorem sector_add {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (z w : ℂ) :
    sector hCE n (z + w) = sector hCE n z * sector hCE n w := by
  unfold sector
  rw [neg_add, add_smul]
  apply NormedSpace.exp_add_of_commute
  show ((-z) • energy hCE n) * ((-w) • energy hCE n) =
    ((-w) • energy hCE n) * ((-z) • energy hCE n)
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_comm (-z) (-w)]

theorem sector_energy_commute {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (z : ℂ) (f : Sector n) :
    energy hCE n (sector hCE n z f) = sector hCE n z (energy hCE n f) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [energy_ae hCE n (sector hCE n z f), sector_ae hCE n z f,
    sector_ae hCE n z (energy hCE n f), energy_ae hCE n f] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_smul, smul_smul, mul_comm]

theorem sector_heat {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (n : ℕ) :
    sector hCE n (t : ℂ) = NativePhotonHeatTransfer.sector hCE ht n := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [sector_ae hCE n (t : ℂ) f,
    NativePhotonHeatTransfer.sector_ae hCE ht n f] with k h₁ h₂
  rw [h₁, h₂]
  simp only [NativePhotonHeatTransfer.weight, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_exp]

theorem sector_unitary {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    sector hCE n (Complex.I * t) = evolution hCE n t := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [sector_ae hCE n (Complex.I * t) f,
    NativePhotonPhysicalEvolution.evolution_ae hCE n t f] with k h₁ h₂
  rw [h₁, h₂]
  have he : -(Complex.I * (t : ℂ)) * (sectorEnergy CE n k : ℂ) =
      Complex.I * (-(t * sectorEnergy CE n k) : ℝ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [he]

theorem sector_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (z : ℂ) (f : Sector n) :
    HasDerivAt (fun w : ℂ => sector hCE n w f)
      (sector hCE n z (-energy hCE n f)) z := by
  have hd := (ContinuousLinearMap.apply ℂ (Sector n) f).hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_exp_smul_const' (-energy hCE n) z)
  have hs : ∀ w : ℂ, w • (-energy hCE n) = (-w) • energy hCE n := by
    intro w
    simp only [smul_neg, neg_smul]
  have hd' : HasDerivAt (fun w : ℂ => sector hCE n w f)
      (-energy hCE n (sector hCE n z f)) z := by
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply, hs, sector,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] using hd
  rw [sector_energy_commute] at hd'
  simpa only [map_neg] using hd'

theorem family_mem {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re)
    (ψ : Carrier) : Memℓp (fun n => sector hCE n z (ψ n)) 2 := by
  apply memℓp_gen
  apply Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (sector_norm_le hCE n hz (ψ n))
      (by norm_num))
  exact (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

def value {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re) (ψ : Carrier) : Carrier :=
  ⟨fun n => sector hCE n z (ψ n), family_mem hCE hz ψ⟩

@[simp] theorem value_apply {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) (n : ℕ) :
    value hCE hz ψ n = sector hCE n z (ψ n) := rfl

theorem value_norm_le {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re)
    (ψ : Carrier) : ‖value hCE hz ψ‖ ≤ ‖ψ‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  apply Real.rpow_le_rpow (tsum_nonneg fun n => by positivity) _ (by norm_num)
  exact Summable.tsum_le_tsum
    (fun n => Real.rpow_le_rpow (norm_nonneg _) (sector_norm_le hCE n hz (ψ n))
      (by norm_num))
    ((lp.memℓp (value hCE hz ψ)).summable (by norm_num))
    ((lp.memℓp ψ).summable (by norm_num))

def linear {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re) : Carrier →ₗ[ℂ] Carrier where
  toFun := value hCE hz
  map_add' ψ φ := lp.ext (funext fun n => map_add (sector hCE n z) (ψ n) (φ n))
  map_smul' c ψ := lp.ext (funext fun n => map_smul (sector hCE n z) c (ψ n))

def transfer {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re) : Carrier →L[ℂ] Carrier :=
  (linear hCE hz).mkContinuous 1 (fun ψ => by simpa using value_norm_le hCE hz ψ)

@[simp] theorem transfer_apply {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) (n : ℕ) :
    transfer hCE hz ψ n = sector hCE n z (ψ n) := rfl

theorem transfer_norm_le {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖transfer hCE hz‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun ψ => by simpa using value_norm_le hCE hz ψ)

theorem transfer_heat {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) :
    transfer hCE (z := (t : ℂ)) ht = NativePhotonHeatTransfer.transfer hCE ht := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  exact congrArg (fun A : Sector n →L[ℂ] Sector n => A (ψ n)) (sector_heat hCE ht n)

theorem transfer_unitary {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (ψ : Carrier) :
    transfer hCE (z := Complex.I * t) (by simp) ψ = fockEvolution hCE t ψ := by
  apply lp.ext
  funext n
  exact congrArg (fun A : Sector n →L[ℂ] Sector n => A (ψ n)) (sector_unitary hCE n t)

theorem transfer_add {CE : ℝ} (hCE : 0 ≤ CE) {z w : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    transfer hCE (z := z + w) (by simpa using add_nonneg hz hw) =
      transfer hCE hz * transfer hCE hw := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  exact congrArg (fun A : Sector n →L[ℂ] Sector n => A (ψ n)) (sector_add hCE n z w)

theorem transfer_domain {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re)
    (ψ : (freeEnergy hCE).domain) : transfer hCE hz (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  rw [freeEnergy_domain]
  have hm := family_mem hCE hz (freeEnergy hCE ψ)
  simpa only [transfer_apply, freeEnergy_apply, sector_energy_commute] using hm

theorem transfer_energy {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ} (hz : 0 ≤ z.re)
    (ψ : (freeEnergy hCE).domain) :
    freeEnergy hCE ⟨transfer hCE hz (ψ : Carrier), transfer_domain hCE hz ψ⟩ =
      transfer hCE hz (freeEnergy hCE ψ) := by
  apply lp.ext
  funext n
  exact sector_energy_commute hCE n z ((ψ : Carrier) n)

def extension {CE : ℝ} (hCE : 0 ≤ CE) (z : ℂ) (ψ : Carrier) : Carrier :=
  if hz : 0 ≤ z.re then transfer hCE hz ψ else 0

theorem extension_eq {CE : ℝ} (hCE : 0 ≤ CE) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) : extension hCE z ψ = transfer hCE hz ψ :=
  dif_pos hz

def approximation {CE : ℝ} (hCE : 0 ≤ CE) (R : ℕ) (z : ℂ) (ψ : Carrier) : Carrier :=
  ∑ n ∈ Finset.range R, lp.single 2 n (sector hCE n z (ψ n))

theorem approximation_eq {CE : ℝ} (hCE : 0 ≤ CE) (R : ℕ) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) :
    approximation hCE R z ψ = truncate R (transfer hCE hz ψ) := rfl

theorem truncate_transfer {CE : ℝ} (hCE : 0 ≤ CE) (R : ℕ) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) :
    truncate R (transfer hCE hz ψ) = transfer hCE hz (truncate R ψ) := by
  classical
  apply lp.ext
  funext n
  simp only [truncate_apply, transfer_apply]
  split_ifs with hn
  · rfl
  · exact (map_zero (sector hCE n z)).symm

theorem approximation_tendstoUniformlyOn {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) :
    TendstoUniformlyOn (fun R z => approximation hCE R z ψ)
      (fun z => extension hCE z ψ) atTop {z : ℂ | 0 ≤ z.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hR := (Metric.tendsto_nhds.mp (truncate_tendsto ψ)) ε hε
  filter_upwards [hR] with R hR z hz
  rw [extension_eq hCE hz, approximation_eq hCE R hz, truncate_transfer]
  rw [dist_eq_norm, ← map_sub]
  exact (value_norm_le hCE hz (ψ - truncate R ψ)).trans_lt
    (by simpa only [dist_eq_norm, norm_sub_rev] using hR)

theorem approximation_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (R : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => approximation hCE R w (ψ : Carrier))
      (approximation hCE R z (-freeEnergy hCE ψ)) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.range R)
    (fun n (_ : n ∈ Finset.range R) =>
      (lp.singleContinuousLinearMap ℂ Sector 2 n).hasFDerivAt.comp_hasDerivAt z
        (sector_hasDerivAt hCE n z ((ψ : Carrier) n)))
  simpa only [approximation, lp.coeFn_neg, Pi.neg_apply, freeEnergy_apply] using hd

theorem extension_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => extension hCE w (ψ : Carrier))
      (transfer hCE hz.le (-freeEnergy hCE ψ)) z := by
  have hu : TendstoUniformlyOn (fun R w => approximation hCE R w (-freeEnergy hCE ψ))
      (fun w => extension hCE w (-freeEnergy hCE ψ)) atTop {w : ℂ | 0 < w.re} :=
    (approximation_tendstoUniformlyOn hCE (-freeEnergy hCE ψ)).mono
      (by intro w hw; exact (show 0 < w.re from hw).le)
  have hs : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := hasDerivAt_of_tendstoUniformlyOn
    (g := fun w => extension hCE w (ψ : Carrier)) hs hu
    (Eventually.of_forall fun R w _ => approximation_hasDerivAt hCE ψ R w)
    (fun w hw => by
      change Tendsto (fun R => approximation hCE R w (ψ : Carrier)) atTop
        (𝓝 (extension hCE w (ψ : Carrier)))
      rw [extension_eq hCE hw.le]
      have he : (fun R => approximation hCE R w (ψ : Carrier)) =
          (fun R => truncate R (transfer hCE hw.le (ψ : Carrier))) :=
        funext fun R => approximation_eq hCE R hw.le (ψ : Carrier)
      rw [he]
      exact truncate_tendsto _) hz
  simpa only [extension_eq hCE hz.le] using hd

open NativePhotonWeylSourceConjugacy NativePhotonSourceHamiltonian
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

def sourceTransfer {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1) {z : ℂ}
    (hz : 0 ≤ z.re) : Carrier →L[ℂ] Carrier :=
  (fullWeyl p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((transfer hCE hz).comp (fullWeyl p).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sourceTransfer_apply {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) :
    sourceTransfer hCE p hz ψ = (fullWeyl p).symm (transfer hCE hz (fullWeyl p ψ)) := rfl

theorem sourceTransfer_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : Carrier) : ‖sourceTransfer hCE p hz ψ‖ ≤ ‖ψ‖ := by
  rw [sourceTransfer_apply, (fullWeyl p).symm.norm_map]
  exact (value_norm_le hCE hz (fullWeyl p ψ)).trans_eq ((fullWeyl p).norm_map ψ)

theorem sourceTransfer_unitary {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1)
    (t : ℝ) (ψ : Carrier) :
    sourceTransfer hCE p (z := Complex.I * t) (by simp) ψ = sourceEvolution hCE p t ψ := by
  rw [sourceTransfer_apply, transfer_unitary]
  rfl

theorem sourceTransfer_domain {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1) {z : ℂ}
    (hz : 0 ≤ z.re) (ψ : (freeEnergy hCE).domain) :
    sourceTransfer hCE p hz (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  apply (fullWeyl_mem_freeEnergy_iff hCE p _).mp
  simpa only [sourceTransfer_apply, LinearIsometryEquiv.apply_symm_apply] using
    transfer_domain hCE hz ⟨fullWeyl p (ψ : Carrier),
      (fullWeyl_mem_freeEnergy_iff hCE p ψ).mpr ψ.property⟩

def sourceExtension {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1) (z : ℂ)
    (ψ : Carrier) : Carrier := (fullWeyl p).symm (extension hCE z (fullWeyl p ψ))

theorem sourceExtension_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE) (p : Sector 1)
    (ψ : (freeEnergy hCE).domain) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => sourceExtension hCE p w (ψ : Carrier))
      (sourceTransfer hCE p hz.le (-hamiltonian hCE p 1 ψ)) z := by
  let v : (freeEnergy hCE).domain :=
    ⟨fullWeyl p (ψ : Carrier), (fullWeyl_mem_freeEnergy_iff hCE p ψ).mpr ψ.property⟩
  have hd := (fullWeyl p).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    z (extension_hasDerivAt hCE v hz)
  have he := hamiltonian_eq_weyl_freeEnergy hCE p ψ
  simpa only [sourceExtension, sourceTransfer_apply, he, map_neg,
    LinearIsometryEquiv.apply_symm_apply, v] using hd

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonComplexTransfer
