import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentRootTail
import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialNumberCore

open Filter LinearPMap NativePhotonPhysicalField NativePhotonNumberOperator
open NativePhotonExponentialVector NativePhotonExponentialGraphSeries
open NativePhotonCoherentRootFilter NativePhotonCoherentRootTail
open NativePhotonFockNumberBounds
open NativePhotonGraphCore NativePhotonGraphCoreAdjoint RecognitionPhysics.Foundation.NativePhotonSectorOperator
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped BigOperators ENNReal Topology InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def numberGraphMass (g : Sector 1) : ℝ :=
  ∑' m, (‖exponentialSector g m‖ ^ 2 +
    ‖numberSector m (exponentialSector g m)‖ ^ 2)

theorem summable_numberGraphMass (g : Sector 1) :
    Summable (fun m => ‖exponentialSector g m‖ ^ 2 +
      ‖numberSector m (exponentialSector g m)‖ ^ 2) := by
  exact (summable_exponentialSector_norm_sq g).add
    (by simpa only [exponentialVector_apply] using
      summable_numberSector_exponentialVector_norm_sq g)

theorem numberGraphMass_nonneg (g : Sector 1) : 0 ≤ numberGraphMass g :=
  tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coherentFilter_mem_numberOperator (g : Sector 1)
    (n M : ℕ) (h ζ : ℂ) :
    coherentFilter g n M h ζ ∈ numberOperator.domain := by
  classical
  unfold coherentFilter
  apply numberOperator.domain.smul_mem
  apply numberOperator.domain.sum_mem
  intro k hk
  exact numberOperator.domain.smul_mem _
    (exponentialVector_mem_numberOperator ((h * ζ ^ k) • g))

theorem rootError_mem_numberOperator (g : Sector 1)
    (n M : ℕ) (h ζ : ℂ) :
    rootError g n M h ζ ∈ numberOperator.domain :=
  numberOperator.domain.sub_mem (coherentFilter_mem_numberOperator g n M h ζ)
    (single_mem_numberOperator_domain n (exponentialSector g n))

def rootErrorNumber (g : Sector 1) (n M : ℕ) (h ζ : ℂ) : Carrier :=
  numberOperator ⟨rootError g n M h ζ,
    rootError_mem_numberOperator g n M h ζ⟩

theorem rootError_sector_number_graph_le
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (m : ℕ) :
    ‖rootError g n M (h : ℂ) ζ m‖ ^ 2 +
      ‖numberSector m (rootError g n M (h : ℂ) ζ m)‖ ^ 2 ≤
      (h ^ M) ^ 2 *
        (‖exponentialSector g m‖ ^ 2 +
          ‖numberSector m (exponentialSector g m)‖ ^ 2) := by
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  by_cases hmn : m = n
  · subst m
    have he : rootError g n M (h : ℂ) ζ n = 0 := by
      change coherentFilter g n M (h : ℂ) ζ n -
        (lp.single 2 n (exponentialSector g n)) n = 0
      rw [coherentFilter_target g hn hζ hhc, lp.single_apply_self, sub_self]
    rw [he]
    simp only [numberSector_apply, smul_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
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
              ‖numberSector (n + r * M)
                (exponentialSector g (n + r * M))‖ ^ 2) := by
          simp only [numberSector_apply, smul_smul, norm_smul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.le, mul_pow,
            norm_mul]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp2
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have he : rootError g n M (h : ℂ) ζ m = 0 := by
        change coherentFilter g n M (h : ℂ) ζ m -
          (lp.single 2 n (exponentialSector g n)) m = 0
        rw [coherentFilter_apply_mod g hn hζ hhc, if_neg hres,
          lp.single_apply_ne 2 n (exponentialSector g n) hmn, sub_self]
      rw [he]
      simp only [numberSector_apply, smul_zero, norm_zero,
        zero_pow (by decide : 2 ≠ 0), zero_add]
      positivity

theorem rootError_number_graph_sq_le
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ‖rootError g n M (h : ℂ) ζ‖ ^ 2 +
      ‖rootErrorNumber g n M (h : ℂ) ζ‖ ^ 2 ≤
        (h ^ M) ^ 2 * numberGraphMass g := by
  have hsum := (hasSum_norm_sq (rootError g n M (h : ℂ) ζ)).add
    (hasSum_norm_sq (rootErrorNumber g n M (h : ℂ) ζ))
  have hmajor := (summable_numberGraphMass g).hasSum.mul_left ((h ^ M) ^ 2)
  exact hasSum_le
    (fun m => rootError_sector_number_graph_le g hn hζ hh hh1 m)
    hsum hmajor

theorem rootError_number_graph_norm_bounds
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ‖rootError g n M (h : ℂ) ζ‖ ≤ h ^ M * Real.sqrt (numberGraphMass g) ∧
    ‖rootErrorNumber g n M (h : ℂ) ζ‖ ≤
      h ^ M * Real.sqrt (numberGraphMass g) := by
  have hb := rootError_number_graph_sq_le g hn hζ hh hh1
  have hs : (h ^ M * Real.sqrt (numberGraphMass g)) ^ 2 =
      (h ^ M) ^ 2 * numberGraphMass g := by
    rw [mul_pow, Real.sq_sqrt (numberGraphMass_nonneg g)]
  have hnon : 0 ≤ h ^ M * Real.sqrt (numberGraphMass g) :=
    mul_nonneg (pow_nonneg hh.le _) (Real.sqrt_nonneg _)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
    rw [hs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  · apply (sq_le_sq₀ (norm_nonneg _) hnon).mp
    rw [hs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hb

theorem rootError_number_graph_tendsto
    (g : Sector 1) {n M : ℕ} (hn : n < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (a : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (ha1 : ∀ k, a k ≤ 1)
    (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => rootError g n M (a k : ℂ) ζ) atTop (𝓝 0) ∧
    Tendsto (fun k => rootErrorNumber g n M (a k : ℂ) ζ) atTop (𝓝 0) := by
  have hM : M ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hn)
  have hb : Tendsto (fun k => a k ^ M * Real.sqrt (numberGraphMass g))
      atTop (𝓝 0) := by
    simpa only [zero_pow hM, zero_mul] using
      (ha0.pow M).mul_const (Real.sqrt (numberGraphMass g))
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (rootError_number_graph_norm_bounds g hn hζ (ha k) (ha1 k)).1) hb
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (rootError_number_graph_norm_bounds g hn hζ (ha k) (ha1 k)).2) hb

theorem rootErrorNumber_eq_sub (g : Sector 1)
    (n M : ℕ) (h ζ : ℂ) :
    rootErrorNumber g n M h ζ =
      numberOperator ⟨coherentFilter g n M h ζ,
        coherentFilter_mem_numberOperator g n M h ζ⟩ -
      lp.single 2 n (numberSector n (exponentialSector g n)) := by
  change numberOperator.toFun
    ((⟨coherentFilter g n M h ζ, coherentFilter_mem_numberOperator g n M h ζ⟩ :
        numberOperator.domain) -
      ⟨lp.single 2 n (exponentialSector g n),
        single_mem_numberOperator_domain n (exponentialSector g n)⟩) = _
  rw [_root_.map_sub]
  congr 1
  exact numberOperator_single n (exponentialSector g n)

theorem exists_single_sector_number_graph_approximation
    (n : ℕ) (g : Sector 1) :
    ∃ u : ℕ → exponentialSpan,
      ∃ hu : ∀ k, (u k : Carrier) ∈ numberOperator.domain,
      Tendsto (fun k => ((u k : Carrier),
          numberOperator ⟨(u k : Carrier), hu k⟩)) atTop
        (𝓝 (lp.single 2 n (exponentialSector g n),
          lp.single 2 n (numberSector n (exponentialSector g n)))) := by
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
  let hu : ∀ k, (u k : Carrier) ∈ numberOperator.domain := fun k =>
    coherentFilter_mem_numberOperator g n (n + 1) (a k : ℂ) ζ
  refine ⟨u, hu, ?_⟩
  have he := rootError_number_graph_tendsto g (Nat.lt_succ_self n) hζ a ha ha1 ha0
  have hfirst : Tendsto (fun k => (u k : Carrier)) atTop
      (𝓝 (lp.single 2 n (exponentialSector g n))) := by
    simpa only [u, rootError, sub_add_cancel, zero_add] using
      he.1.add_const (lp.single 2 n (exponentialSector g n))
  have hsecond : Tendsto
      (fun k => numberOperator ⟨(u k : Carrier), hu k⟩) atTop
      (𝓝 (lp.single 2 n (numberSector n (exponentialSector g n)))) := by
    simpa only [u, hu, rootErrorNumber_eq_sub, sub_add_cancel, zero_add] using
      he.2.add_const (lp.single 2 n (numberSector n (exponentialSector g n)))
  exact hfirst.prodMk_nhds hsecond

def numberGraphPoint : numberOperator.domain →ₗ[ℂ] Carrier × Carrier :=
  numberOperator.domain.subtype.prod numberOperator.toFun

def exponentialNumberDomain (u : exponentialSpan) : numberOperator.domain :=
  ⟨(u : Carrier), by
    rcases u with ⟨u, c, rfl⟩
    simp only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum]
    apply numberOperator.domain.sum_mem
    intro g hg
    exact numberOperator.domain.smul_mem _ (exponentialVector_mem_numberOperator g)⟩

def exponentialNumberGraph : Submodule ℂ (Carrier × Carrier) :=
  numberOperator.graph ⊓ exponentialSpan.comap (LinearMap.fst ℂ Carrier Carrier)

theorem exponential_numberGraphPoint_mem (u : exponentialSpan) :
    numberGraphPoint (exponentialNumberDomain u) ∈ exponentialNumberGraph := by
  change ((u : Carrier), numberOperator (exponentialNumberDomain u)) ∈
    numberOperator.graph ∧ (u : Carrier) ∈ exponentialSpan
  exact ⟨numberOperator.mem_graph (exponentialNumberDomain u), u.property⟩

def numberSingleGraph (n : ℕ) : Sector n →L[ℂ] Carrier × Carrier :=
  (lp.singleContinuousLinearMap ℂ Sector 2 n).prod
    ((lp.singleContinuousLinearMap ℂ Sector 2 n).comp (numberSector n))

theorem homogeneous_number_graph_mem_closure (n : ℕ) (g : Sector 1) :
    numberSingleGraph n (exponentialSector g n) ∈
      exponentialNumberGraph.topologicalClosure := by
  obtain ⟨u, hu, ht⟩ := exists_single_sector_number_graph_approximation n g
  change numberSingleGraph n (exponentialSector g n) ∈
    closure (exponentialNumberGraph : Set (Carrier × Carrier))
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun k => by
    have heq : exponentialNumberDomain (u k) =
        ⟨(u k : Carrier), hu k⟩ := by
      apply Subtype.ext
      rfl
    simpa only [numberGraphPoint, numberSingleGraph, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, heq] using
      exponential_numberGraphPoint_mem (u k)

theorem single_number_graph_mem_closure (n : ℕ) (f : Sector n) :
    numberSingleGraph n f ∈ exponentialNumberGraph.topologicalClosure := by
  let T : Submodule ℂ (Sector n) :=
    exponentialNumberGraph.topologicalClosure.comap (numberSingleGraph n).toLinearMap
  have hT : IsClosed (T : Set (Sector n)) :=
    exponentialNumberGraph.isClosed_topologicalClosure.preimage
      (numberSingleGraph n).continuous
  have hs : Submodule.span ℂ (Set.range (fun g : Sector 1 => exponentialSector g n)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact homogeneous_number_graph_mem_closure n g
  have ht : (⊤ : Submodule ℂ (Sector n)) ≤ T := by
    simpa only [exponentialSectors_span_dense] using
      (Submodule.span ℂ
        (Set.range (fun g : Sector 1 => exponentialSector g n))).topologicalClosure_minimal hs hT
  exact ht (show f ∈ (⊤ : Submodule ℂ (Sector n)) from trivial)

theorem truncate_number_graph_mem_closure (R : ℕ) (ψ : Carrier) :
    numberGraphPoint (truncateDomain numberSector R ψ) ∈
      exponentialNumberGraph.topologicalClosure := by
  change numberGraphPoint
    (∑ n ∈ Finset.range R,
      (⟨lp.single 2 n (ψ n), single_mem_maximalDomain numberSector n (ψ n)⟩ :
        numberOperator.domain)) ∈ _
  rw [map_sum]
  apply exponentialNumberGraph.topologicalClosure.sum_mem
  intro n hn
  change (lp.single 2 n (ψ n),
    numberOperator ⟨lp.single 2 n (ψ n),
      single_mem_maximalDomain numberSector n (ψ n)⟩) ∈ _
  rw [numberOperator_single]
  exact single_number_graph_mem_closure n (ψ n)

theorem numberGraphPoint_mem_exponentialNumberGraph_closure
    (ψ : numberOperator.domain) :
    numberGraphPoint ψ ∈ exponentialNumberGraph.topologicalClosure := by
  apply exponentialNumberGraph.isClosed_topologicalClosure.mem_of_tendsto
    (truncate_graph_tendsto numberSector ψ)
  exact Eventually.of_forall fun R =>
    truncate_number_graph_mem_closure R (ψ : Carrier)

theorem exponentialNumberGraph_topologicalClosure :
    exponentialNumberGraph.topologicalClosure = numberOperator.graph := by
  apply le_antisymm
  · exact exponentialNumberGraph.topologicalClosure_minimal inf_le_left
      numberOperator_isClosed
  · intro p hp
    obtain ⟨ψ, rfl⟩ := (LinearPMap.mem_graph_iff' numberOperator).mp hp
    exact numberGraphPoint_mem_exponentialNumberGraph_closure ψ

theorem number_pairing_of_exponential_span (y w : Carrier)
    (hTest : ∀ u : exponentialSpan,
      inner ℂ w (u : Carrier) =
        inner ℂ y (numberOperator (exponentialNumberDomain u))) :
    ∀ x : numberOperator.domain,
      inner ℂ w (x : Carrier) = inner ℂ y (numberOperator x) := by
  intro x
  let F : Carrier × Carrier → ℂ := fun p =>
    inner ℂ y p.2 - inner ℂ w p.1
  have hF : Continuous F :=
    (continuous_const.inner (𝕜 := ℂ) continuous_snd).sub
      (continuous_const.inner (𝕜 := ℂ) continuous_fst)
  have hclosed : IsClosed {p | F p = 0} :=
    isClosed_singleton.preimage hF
  have hsub : (exponentialNumberGraph : Set (Carrier × Carrier)) ⊆ {p | F p = 0} := by
    intro p hp
    change p ∈ numberOperator.graph ∧ p.1 ∈ exponentialSpan at hp
    obtain ⟨v, rfl⟩ := (LinearPMap.mem_graph_iff' numberOperator).mp hp.1
    have hv : (v : Carrier) ∈ exponentialSpan := hp.2
    let u : exponentialSpan := ⟨(v : Carrier), hv⟩
    change F ((v : Carrier), numberOperator v) = 0
    change inner ℂ y (numberOperator v) - inner ℂ w (v : Carrier) = 0
    exact sub_eq_zero.mpr (hTest u).symm
  have hclosure : closure (exponentialNumberGraph : Set (Carrier × Carrier)) ⊆
      {p | F p = 0} := hclosed.closure_subset_iff.mpr hsub
  have hx := hclosure (numberGraphPoint_mem_exponentialNumberGraph_closure x)
  change F ((x : Carrier), numberOperator x) = 0 at hx
  change inner ℂ y (numberOperator x) - inner ℂ w (x : Carrier) = 0 at hx
  exact (sub_eq_zero.mp hx).symm

end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialNumberCore
end
