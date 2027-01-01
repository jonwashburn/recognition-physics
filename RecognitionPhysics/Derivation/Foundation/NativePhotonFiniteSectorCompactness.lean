import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveFormGround
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSectorCompactness

open Filter RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonGraphCore
open scoped BigOperators ENNReal Topology

noncomputable section

variable {H : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

def MomentBound (u : FockHilbert H) (M : ℝ) : Prop :=
  ∀ s : Finset ℕ, ∑ n ∈ s, (n : ℝ) * ‖u n‖ ^ 2 ≤ M

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem MomentBound.nonneg {u : FockHilbert H} {M : ℝ}
    (h : MomentBound u M) : 0 ≤ M := by
  simpa using h ∅

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem MomentBound.summable {u : FockHilbert H} {M : ℝ}
    (h : MomentBound u M) :
    Summable (fun n : ℕ => (n : ℝ) * ‖u n‖ ^ 2) :=
  summable_of_sum_le (fun n => by positivity) h

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem MomentBound.tsum_le {u : FockHilbert H} {M : ℝ}
    (h : MomentBound u M) :
    (∑' n : ℕ, (n : ℝ) * ‖u n‖ ^ 2) ≤ M :=
  h.summable.tsum_le_of_sum_le h

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem momentBound_iff (u : FockHilbert H) (M : ℝ) :
    MomentBound u M ↔
      Summable (fun n : ℕ => (n : ℝ) * ‖u n‖ ^ 2) ∧
      (∑' n : ℕ, (n : ℝ) * ‖u n‖ ^ 2) ≤ M := by
  constructor
  · intro h
    exact ⟨h.summable, h.tsum_le⟩
  · rintro ⟨hs, hM⟩ s
    exact (Summable.sum_le_tsum s (fun n _ => by positivity) hs).trans hM

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem hasSum_sector_norm_sq (u : FockHilbert H) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem norm_sq_le_of_finite_sums (u : FockHilbert H) (C : ℝ)
    (h : ∀ s : Finset ℕ, ∑ n ∈ s, ‖u n‖ ^ 2 ≤ C) :
    ‖u‖ ^ 2 ≤ C := by
  rw [← (hasSum_sector_norm_sq u).tsum_eq]
  exact (hasSum_sector_norm_sq u).summable.tsum_le_of_sum_le h

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in

theorem tail_finite_sum_le {u : FockHilbert H} {M : ℝ}
    (hu : MomentBound u M) {R : ℕ} (hR : 0 < R)
    (s : Finset ℕ) (hs : ∀ n ∈ s, R ≤ n) :
    ∑ n ∈ s, ‖u n‖ ^ 2 ≤ M / (R : ℝ) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  apply (le_div_iff₀ hR').2
  calc
    (∑ n ∈ s, ‖u n‖ ^ 2) * (R : ℝ) =
        ∑ n ∈ s, (R : ℝ) * ‖u n‖ ^ 2 := by
      rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ n ∈ s, (n : ℝ) * ‖u n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hs n hn
    _ ≤ M := hu s

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem truncate_apply (R : ℕ) (u : FockHilbert H) (n : ℕ) :
    truncate R u n = if n < R then u n else 0 := by
  simp only [truncate, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Finset.sum_pi_single, Finset.mem_range]

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in

theorem norm_sub_truncate_sq_le {u : FockHilbert H} {M : ℝ}
    (hu : MomentBound u M) {R : ℕ} (hR : 0 < R) :
    ‖u - truncate R u‖ ^ 2 ≤ M / (R : ℝ) := by
  apply norm_sq_le_of_finite_sums
  intro s
  have heq : (∑ n ∈ s, ‖(u - truncate R u) n‖ ^ 2) =
      ∑ n ∈ s.filter (fun n => R ≤ n), ‖u n‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnR : n < R
    · simp [truncate_apply, hnR, Nat.not_le_of_lt hnR]
    · simp [truncate_apply, hnR, Nat.le_of_not_gt hnR]
  rw [heq]
  exact tail_finite_sum_le hu hR _ fun n hn => (Finset.mem_filter.mp hn).2

private theorem norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E]
    (x y : E) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (x - y)) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in

theorem norm_sub_sq_le_head_add_tail {u v : FockHilbert H} {M : ℝ}
    (hu : MomentBound u M) (hv : MomentBound v M)
    {R : ℕ} (hR : 0 < R) :
    ‖u - v‖ ^ 2 ≤
      (∑ n ∈ Finset.range R, ‖u n - v n‖ ^ 2) + 4 * M / (R : ℝ) := by
  apply norm_sq_le_of_finite_sums
  intro s
  change (∑ n ∈ s, ‖u n - v n‖ ^ 2) ≤ _
  let a := s.filter (fun n => n < R)
  let b := s.filter (fun n => ¬n < R)
  have ha : a ⊆ Finset.range R := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hb : ∀ n ∈ b, R ≤ n := by
    intro n hn
    exact Nat.le_of_not_gt (Finset.mem_filter.mp hn).2
  have hhead : (∑ n ∈ a, ‖u n - v n‖ ^ 2) ≤
      ∑ n ∈ Finset.range R, ‖u n - v n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ha (fun n _ _ => sq_nonneg _)
  have hut := tail_finite_sum_le hu hR b hb
  have hvt := tail_finite_sum_le hv hR b hb
  have htail : (∑ n ∈ b, ‖u n - v n‖ ^ 2) ≤ 4 * M / (R : ℝ) := by
    calc
      _ ≤ ∑ n ∈ b, (2 * ‖u n‖ ^ 2 + 2 * ‖v n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => norm_sub_sq_le_two _ _
      _ = 2 * (∑ n ∈ b, ‖u n‖ ^ 2) +
          2 * (∑ n ∈ b, ‖v n‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (M / (R : ℝ)) + 2 * (M / (R : ℝ)) := by
        nlinarith
      _ = 4 * M / (R : ℝ) := by ring
  have hsplit : (∑ n ∈ a, ‖u n - v n‖ ^ 2) +
      (∑ n ∈ b, ‖u n - v n‖ ^ 2) =
      ∑ n ∈ s, ‖u n - v n‖ ^ 2 :=
    Finset.sum_filter_add_sum_filter_not s (fun n => n < R) _
  rw [← hsplit]
  exact add_le_add hhead htail

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in
theorem momentBound_of_pointwise {u : ℕ → FockHilbert H}
    {v : FockHilbert H} {M : ℝ}
    (hu : ∀ j, MomentBound (u j) M)
    (hp : Tendsto (fun j n => u j n) atTop (𝓝 (fun n => v n))) :
    MomentBound v M := by
  intro s
  have hc : Continuous (fun w : ∀ n, H n =>
      ∑ n ∈ s, (n : ℝ) * ‖w n‖ ^ 2) := by fun_prop
  exact le_of_tendsto (hc.continuousAt.tendsto.comp hp)
    (Eventually.of_forall fun j => hu j s)

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in

theorem tendsto_of_pointwise_of_momentBound {u : ℕ → FockHilbert H}
    {v : FockHilbert H} {M : ℝ}
    (hu : ∀ j, MomentBound (u j) M)
    (hp : Tendsto (fun j n => u j n) atTop (𝓝 (fun n => v n))) :
    Tendsto u atTop (𝓝 v) := by
  have hv := momentBound_of_pointwise hu hp
  have hM : 0 ≤ M := hv.nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨R, hR⟩ := exists_nat_gt (8 * M / ε ^ 2 + 1)
  have hRpos : (0 : ℝ) < R := by
    have hnonneg : 0 ≤ 8 * M / ε ^ 2 := by positivity
    linarith
  have hRN : 0 < R := by exact_mod_cast hRpos
  have hRsmall : 8 * M / ε ^ 2 < (R : ℝ) := by linarith
  have hmul : 8 * M < (R : ℝ) * ε ^ 2 :=
    (div_lt_iff₀ he2).mp hRsmall
  have htail : 4 * M / (R : ℝ) < ε ^ 2 / 2 := by
    apply (div_lt_iff₀ hRpos).2
    nlinarith
  have hc : Continuous (fun w : ∀ n, H n =>
      ∑ n ∈ Finset.range R, ‖w n - v n‖ ^ 2) := by fun_prop
  have ht : Tendsto
      (fun j => ∑ n ∈ Finset.range R, ‖u j n - v n‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hc.continuousAt.tendsto.comp hp
  have hevent : ∀ᶠ j in atTop,
      (∑ n ∈ Finset.range R, ‖u j n - v n‖ ^ 2) < ε ^ 2 / 2 :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hevent] with j hj
  have hdist := norm_sub_sq_le_head_add_tail (hu j) hv hRN
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u j - v)]

section FiniteSectors

variable [∀ n, FiniteDimensional ℂ (H n)]

omit [∀ n, CompleteSpace (H n)] in

theorem exists_strong_subsequence_of_momentBound
    (u : ℕ → FockHilbert H) (A M : ℝ)
    (hA : ∀ j, ‖u j‖ ≤ A)
    (hM : ∀ j, MomentBound (u j) M) :
    ∃ v : FockHilbert H, ‖v‖ ≤ A ∧ MomentBound v M ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  letI : ∀ n, ProperSpace (H n) := fun n =>
    FiniteDimensional.proper ℂ (H n)
  let S : Set (∀ n, H n) :=
    Set.pi Set.univ (fun n => Metric.closedBall (0 : H n) A)
  have hS : IsCompact S :=
    isCompact_univ_pi fun n => isCompact_closedBall (0 : H n) A
  have huS : ∀ j, (fun n => u j n) ∈ S := by
    intro j n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (u j) n).trans (hA j)
  obtain ⟨v, hvS, φ, hφ, hp⟩ := hS.tendsto_subseq huS
  have hp' : Tendsto (fun j n => u (φ j) n) atTop (𝓝 v) := by
    simpa only [Function.comp_def] using hp
  have hb : Bornology.IsBounded (Set.range (fun j => u (φ j))) := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨A, ?_⟩
    rintro x ⟨j, rfl⟩
    exact hA (φ j)
  have hvlp : Memℓp v 2 := lp.memℓp_of_tendsto hb hp'
  let w : FockHilbert H := ⟨v, hvlp⟩
  have hpw : Tendsto (fun j n => u (φ j) n) atTop (𝓝 (fun n => w n)) := hp'
  have hwA : ‖w‖ ≤ A := lp.norm_le_of_tendsto
    (Eventually.of_forall fun j => hA (φ j)) hpw
  have hwM : MomentBound w M :=
    momentBound_of_pointwise (fun j => hM (φ j)) hpw
  refine ⟨w, hwA, hwM, φ, hφ, ?_⟩
  exact tendsto_of_pointwise_of_momentBound (fun j => hM (φ j)) hpw

def momentBall (A M : ℝ) : Set (FockHilbert H) :=
  {u | ‖u‖ ≤ A ∧ MomentBound u M}

omit [∀ n, CompleteSpace (H n)] in
theorem isCompact_momentBall (A M : ℝ) :
    IsCompact (momentBall (H := H) A M) := by
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨v, hvA, hvM, φ, hφ, ht⟩ :=
    exists_strong_subsequence_of_momentBound u A M
      (fun j => (hu j).1) (fun j => (hu j).2)
  exact ⟨v, ⟨hvA, hvM⟩, φ, hφ, ht⟩

omit [∀ n, CompleteSpace (H n)] in
theorem totallyBounded_momentBall (A M : ℝ) :
    TotallyBounded (momentBall (H := H) A M) :=
  (isCompact_momentBall A M).totallyBounded

omit [∀ n, CompleteSpace (H n)] in

theorem exists_strong_subsequence_of_number_expectation
    (u : ℕ → FockHilbert H) (A M : ℝ)
    (hA : ∀ j, ‖u j‖ ≤ A)
    (hs : ∀ j, Summable (fun n : ℕ => (n : ℝ) * ‖u j n‖ ^ 2))
    (hM : ∀ j, (∑' n : ℕ, (n : ℝ) * ‖u j n‖ ^ 2) ≤ M) :
    ∃ v : FockHilbert H, ‖v‖ ≤ A ∧
      Summable (fun n : ℕ => (n : ℝ) * ‖v n‖ ^ 2) ∧
      (∑' n : ℕ, (n : ℝ) * ‖v n‖ ^ 2) ≤ M ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  obtain ⟨v, hvA, hvM, φ, hφ, ht⟩ :=
    exists_strong_subsequence_of_momentBound u A M hA
      (fun j => (momentBound_iff (u j) M).2 ⟨hs j, hM j⟩)
  exact ⟨v, hvA, hvM.summable, hvM.tsum_le, φ, hφ, ht⟩

omit [∀ n, CompleteSpace (H n)] in

theorem exists_normalized_strong_subsequence
    (u : ℕ → FockHilbert H) (M : ℝ)
    (hunit : ∀ j, ‖u j‖ = 1)
    (hs : ∀ j, Summable (fun n : ℕ => (n : ℝ) * ‖u j n‖ ^ 2))
    (hM : ∀ j, (∑' n : ℕ, (n : ℝ) * ‖u j n‖ ^ 2) ≤ M) :
    ∃ v : FockHilbert H, ‖v‖ = 1 ∧
      Summable (fun n : ℕ => (n : ℝ) * ‖v n‖ ^ 2) ∧
      (∑' n : ℕ, (n : ℝ) * ‖v n‖ ^ 2) ≤ M ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  obtain ⟨v, hvA, hvs, hvM, φ, hφ, ht⟩ :=
    exists_strong_subsequence_of_number_expectation u 1 M
      (fun j => (hunit j).le) hs hM
  have hvnorm : ‖v‖ = 1 := by
    have h := ht.norm
    simp only [Function.comp_apply, hunit] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact ⟨v, hvnorm, hvs, hvM, φ, hφ, ht⟩

theorem exists_normalized_ground_of_number_expectation
    (A : FockHilbert H →ₗ.[ℂ] FockHilbert H) (hA : IsSelfAdjoint A) (e M : ℝ)
    (hFloor : ∀ v : A.domain,
      0 ≤ (inner ℂ (v : FockHilbert H)
        (A v - (e : ℂ) • (v : FockHilbert H))).re)
    (u : ℕ → A.domain) (hunit : ∀ j, ‖(u j : FockHilbert H)‖ = 1)
    (hs : ∀ j, Summable (fun n : ℕ =>
      (n : ℝ) * ‖(u j : FockHilbert H) n‖ ^ 2))
    (hM : ∀ j, (∑' n : ℕ, (n : ℝ) * ‖(u j : FockHilbert H) n‖ ^ 2) ≤ M)
    (hEnergy : Tendsto (fun j => (inner ℂ (u j : FockHilbert H)
      (A (u j) - (e : ℂ) • (u j : FockHilbert H))).re) atTop (𝓝 0)) :
    ∃ x : FockHilbert H, ‖x‖ = 1 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (e : ℂ) • x := by
  obtain ⟨x, hNorm, _, _, σ, hσ, hStrong⟩ :=
    exists_normalized_strong_subsequence (fun j => (u j : FockHilbert H))
      M hunit hs hM
  have hWeak : NativePhotonWeakGround.WeakInnerTendsto atTop
      (fun j => (u (σ j) : FockHilbert H)) x := by
    intro v
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).inner
      (𝕜 := ℂ) hStrong
  obtain ⟨hx, hValue⟩ := NativePhotonPositiveFormGround.weak_minimizing_eigenvector
    A hA e hFloor (fun j => u (σ j)) x hWeak (hEnergy.comp hσ.tendsto_atTop)
  exact ⟨x, hNorm, hx, hValue⟩

end FiniteSectors
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSectorCompactness
