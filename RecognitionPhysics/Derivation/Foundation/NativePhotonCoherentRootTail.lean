import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootFilter
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootTail

open Filter NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonExponentialGraphSeries NativePhotonCoherentRootFilter
open NativePhotonFockNumberBounds RecognitionPhysics.Foundation.NativePhotonSectorOperator
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open scoped BigOperators ENNReal Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def graphMass {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) : ℝ :=
  ∑' m, (‖exponentialSector g m‖ ^ 2 + ‖energy hCE m (exponentialSector g m)‖ ^ 2)

theorem graphMass_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    0 ≤ graphMass hCE g :=
  tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

def rootError (g : Sector 1) (n M : ℕ) (h ζ : ℂ) : Carrier :=
  coherentFilter g n M h ζ - lp.single 2 n (exponentialSector g n)

theorem coherentFilter_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (n M : ℕ) (h ζ : ℂ) :
    coherentFilter g n M h ζ ∈ (freeEnergy hCE).domain := by
  classical
  unfold coherentFilter
  apply (freeEnergy hCE).domain.smul_mem
  apply (freeEnergy hCE).domain.sum_mem
  intro k hk
  exact (freeEnergy hCE).domain.smul_mem _
    (exponentialVector_mem_freeEnergy hCE ((h * ζ ^ k) • g))

theorem rootError_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (n M : ℕ) (h ζ : ℂ) :
    rootError g n M h ζ ∈ (freeEnergy hCE).domain :=
  (freeEnergy hCE).domain.sub_mem (coherentFilter_mem_freeEnergy hCE g n M h ζ)
    (single_mem_maximalDomain (energy hCE) n (exponentialSector g n))

def rootErrorEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (n M : ℕ) (h ζ : ℂ) : Carrier :=
  freeEnergy hCE ⟨rootError g n M h ζ, rootError_mem_freeEnergy hCE g n M h ζ⟩

theorem rootError_sector_graph_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (m : ℕ) :
    ‖rootError g n M (h : ℂ) ζ m‖ ^ 2 +
      ‖energy hCE m (rootError g n M (h : ℂ) ζ m)‖ ^ 2 ≤
      (h ^ M) ^ 2 *
        (‖exponentialSector g m‖ ^ 2 + ‖energy hCE m (exponentialSector g m)‖ ^ 2) := by
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  by_cases hmn : m = n
  · subst m
    have he : rootError g n M (h : ℂ) ζ n = 0 := by
      change coherentFilter g n M (h : ℂ) ζ n -
        (lp.single 2 n (exponentialSector g n)) n = 0
      rw [coherentFilter_target g hn hζ hhc, lp.single_apply_self, sub_self]
    rw [he]
    simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    positivity
  · by_cases hres : m % M = n
    · obtain ⟨r, rfl⟩ := (surviving_sector_iff hn).mp hres
      have hr : r ≠ 0 := by
        intro hr
        subst r
        simp at hmn
      have hMr : M ≤ r * M := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right M (Nat.one_le_iff_ne_zero.mpr hr)
      have hp : h ^ (r * M) ≤ h ^ M := pow_le_pow_of_le_one hh.le hh1 hMr
      have hp2 : (h ^ (r * M)) ^ 2 ≤ (h ^ M) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hh.le _) hp 2
      have he : rootError g n M (h : ℂ) ζ (n + r * M) =
          (h : ℂ) ^ (r * M) • exponentialSector g (n + r * M) := by
        change coherentFilter g n M (h : ℂ) ζ (n + r * M) -
          (lp.single 2 n (exponentialSector g n)) (n + r * M) = _
        rw [coherentFilter_progression g hn hζ hhc,
          lp.single_apply_ne 2 n (exponentialSector g n) hmn, sub_zero]
      rw [he]
      calc
        _ = (h ^ (r * M)) ^ 2 *
            (‖exponentialSector g (n + r * M)‖ ^ 2 +
              ‖energy hCE (n + r * M) (exponentialSector g (n + r * M))‖ ^ 2) := by
          simp only [map_smul, norm_smul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hh.le, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp2
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have he : rootError g n M (h : ℂ) ζ m = 0 := by
        change coherentFilter g n M (h : ℂ) ζ m -
          (lp.single 2 n (exponentialSector g n)) m = 0
        rw [coherentFilter_apply_mod g hn hζ hhc, if_neg hres,
          lp.single_apply_ne 2 n (exponentialSector g n) hmn, sub_self]
      rw [he]
      simp only [map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      positivity

theorem rootError_graph_sq_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ‖rootError g n M (h : ℂ) ζ‖ ^ 2 +
      ‖rootErrorEnergy hCE g n M (h : ℂ) ζ‖ ^ 2 ≤
        (h ^ M) ^ 2 * graphMass hCE g := by
  have hsum := (hasSum_norm_sq (rootError g n M (h : ℂ) ζ)).add
    (hasSum_norm_sq (rootErrorEnergy hCE g n M (h : ℂ) ζ))
  have hmajor := (summable_exponentialSector_graph_sq hCE g).hasSum.mul_left ((h ^ M) ^ 2)
  exact hasSum_le (fun m => rootError_sector_graph_le hCE g hn hζ hh hh1 m) hsum hmajor

theorem rootError_graph_norm_bounds {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ‖rootError g n M (h : ℂ) ζ‖ ≤ h ^ M * Real.sqrt (graphMass hCE g) ∧
    ‖rootErrorEnergy hCE g n M (h : ℂ) ζ‖ ≤ h ^ M * Real.sqrt (graphMass hCE g) := by
  have hb := rootError_graph_sq_le hCE g hn hζ hh hh1
  have hs : (h ^ M * Real.sqrt (graphMass hCE g)) ^ 2 =
      (h ^ M) ^ 2 * graphMass hCE g := by
    rw [mul_pow, Real.sq_sqrt (graphMass_nonneg hCE g)]
  have hnon : 0 ≤ h ^ M * Real.sqrt (graphMass hCE g) :=
    mul_nonneg (pow_nonneg hh.le _) (Real.sqrt_nonneg _)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
    rw [hs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  · apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
    rw [hs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb

theorem rootError_graph_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (a : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (ha1 : ∀ k, a k ≤ 1)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => rootError g n M (a k : ℂ) ζ) atTop (𝓝 0) ∧
    Tendsto (fun k => rootErrorEnergy hCE g n M (a k : ℂ) ζ) atTop (𝓝 0) := by
  have hM : M ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hn)
  have hb : Tendsto (fun k => a k ^ M * Real.sqrt (graphMass hCE g)) atTop (𝓝 0) := by
    simpa only [zero_pow hM, zero_mul] using
      (ha0.pow M).mul_const (Real.sqrt (graphMass hCE g))
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (rootError_graph_norm_bounds hCE g hn hζ (ha k) (ha1 k)).1) hb
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (rootError_graph_norm_bounds hCE g hn hζ (ha k) (ha1 k)).2) hb

theorem rootErrorEnergy_eq_sub {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (n M : ℕ) (h ζ : ℂ) :
    rootErrorEnergy hCE g n M h ζ =
      freeEnergy hCE ⟨coherentFilter g n M h ζ,
        coherentFilter_mem_freeEnergy hCE g n M h ζ⟩ -
      lp.single 2 n (energy hCE n (exponentialSector g n)) := by
  change (freeEnergy hCE).toFun
    ((⟨coherentFilter g n M h ζ, coherentFilter_mem_freeEnergy hCE g n M h ζ⟩ :
        (freeEnergy hCE).domain) -
      ⟨lp.single 2 n (exponentialSector g n),
        single_mem_maximalDomain (energy hCE) n (exponentialSector g n)⟩) = _
  rw [map_sub]
  congr 1
  exact operator_single (energy hCE) n (exponentialSector g n)

theorem exists_single_sector_graph_approximation {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (g : Sector 1) :
    ∃ u : ℕ → exponentialSpan,
      ∃ hu : ∀ k, (u k : Carrier) ∈ (freeEnergy hCE).domain,
      Tendsto (fun k => ((u k : Carrier), freeEnergy hCE ⟨(u k : Carrier), hu k⟩))
        atTop (𝓝 (lp.single 2 n (exponentialSector g n),
          lp.single 2 n (energy hCE n (exponentialSector g n)))) := by
  let a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ha : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    dsimp [a]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    simp only [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ζ := filterRoot (n + 1)
  have hζ : IsPrimitiveRoot ζ (n + 1) := filterRoot_primitive (Nat.succ_pos n)
  let u : ℕ → exponentialSpan := fun k =>
    ⟨coherentFilter g n (n + 1) (a k : ℂ) ζ,
      coherentFilter_mem_span g n (n + 1) (a k : ℂ) ζ⟩
  let hu : ∀ k, (u k : Carrier) ∈ (freeEnergy hCE).domain := fun k =>
    coherentFilter_mem_freeEnergy hCE g n (n + 1) (a k : ℂ) ζ
  refine ⟨u, hu, ?_⟩
  have he := rootError_graph_tendsto hCE g (Nat.lt_succ_self n) hζ a ha ha1 ha0
  have hfirst : Tendsto (fun k => (u k : Carrier)) atTop
      (𝓝 (lp.single 2 n (exponentialSector g n))) := by
    simpa only [u, rootError, sub_add_cancel, zero_add] using
      he.1.add_const (lp.single 2 n (exponentialSector g n))
  have hsecond : Tendsto (fun k => freeEnergy hCE ⟨(u k : Carrier), hu k⟩) atTop
      (𝓝 (lp.single 2 n (energy hCE n (exponentialSector g n)))) := by
    simpa only [u, hu, rootErrorEnergy_eq_sub, sub_add_cancel, zero_add] using
      he.2.add_const (lp.single 2 n (energy hCE n (exponentialSector g n)))
  exact hfirst.prodMk_nhds hsecond

end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootTail
end
