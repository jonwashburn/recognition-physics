import RecognitionPhysics.Derivation.Foundation.NativePhotonFreeResolvent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCompactDiagonal

open Filter NativePhotonFreeResolvent RecognitionPhysics.Foundation.NativePhotonSectorOperator
open scoped ENNReal Topology

noncomputable section

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

theorem isCompactOperator_of_finiteDimensional_codomain
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →L[ℂ] F) : IsCompactOperator T := by
  letI : ProperSpace F := FiniteDimensional.proper ℂ F
  refine ⟨Metric.closedBall (0 : F) (‖T‖ + 1), isCompact_closedBall _ _, ?_⟩
  apply mem_of_superset (Metric.ball_mem_nhds (0 : E) zero_lt_one)
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hx1 : ‖x‖ ≤ 1 := by
    simpa only [dist_eq_norm, sub_zero] using (Metric.mem_ball.mp hx).le
  calc
    ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg T)
    _ ≤ ‖T‖ + 1 := by linarith

def coordinate (n : ℕ) : FockHilbert H →L[ℂ] H n :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ψ n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun ψ => by
      simpa only [one_mul] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ n)

@[simp] theorem coordinate_apply (n : ℕ) (ψ : FockHilbert H) :
    coordinate n ψ = ψ n := rfl

def sectorComponent (T : ∀ n, H n →L[ℂ] H n) (n : ℕ) :
    FockHilbert H →L[ℂ] FockHilbert H :=
  (lp.singleContinuousLinearMap ℂ H 2 n).comp ((T n).comp (coordinate n))

@[simp] theorem sectorComponent_apply (T : ∀ n, H n →L[ℂ] H n)
    (n : ℕ) (ψ : FockHilbert H) :
    sectorComponent T n ψ = lp.single 2 n (T n (ψ n)) := rfl

theorem sectorComponent_isCompact [∀ n, FiniteDimensional ℂ (H n)]
    (T : ∀ n, H n →L[ℂ] H n) (n : ℕ) :
    IsCompactOperator (sectorComponent T n) := by
  have hmid : IsCompactOperator ((T n).comp (coordinate n)) :=
    isCompactOperator_of_finiteDimensional_codomain ((T n).comp (coordinate n))
  simpa only [sectorComponent, ContinuousLinearMap.coe_comp'] using
    hmid.clm_comp (lp.singleContinuousLinearMap ℂ H 2 n)

def cutoffDiagonal (T : ∀ n, H n →L[ℂ] H n) (N : ℕ) :
    FockHilbert H →L[ℂ] FockHilbert H :=
  ∑ n ∈ Finset.range (N + 1), sectorComponent T n

@[simp] theorem cutoffDiagonal_apply (T : ∀ n, H n →L[ℂ] H n)
    (N : ℕ) (ψ : FockHilbert H) (m : ℕ) :
    cutoffDiagonal T N ψ m = if m ≤ N then T m (ψ m) else 0 := by
  simp only [cutoffDiagonal, ContinuousLinearMap.sum_apply, sectorComponent_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  by_cases hm : m ≤ N
  · rw [if_pos hm]
    have hmm : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm)
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      rw [Pi.single_eq_of_ne hnm.symm]
    · exact fun h => (h hmm).elim
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro n hn
    have hnm : n ≠ m := by
      intro h
      subst n
      exact hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    rw [Pi.single_eq_of_ne hnm.symm]

theorem cutoffDiagonal_isCompact [∀ n, FiniteDimensional ℂ (H n)]
    (T : ∀ n, H n →L[ℂ] H n) (N : ℕ) :
    IsCompactOperator (cutoffDiagonal T N) := by
  unfold cutoffDiagonal
  induction Finset.range (N + 1) using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero :
      IsCompactOperator (0 : FockHilbert H →L[ℂ] FockHilbert H))
  | @insert n s hn ih =>
      simpa only [Finset.sum_insert hn] using (sectorComponent_isCompact T n).add ih

theorem boundedDiagonal_sub_cutoff_norm_le
    (T : ∀ n, H n →L[ℂ] H n) (c : ℝ) (hc : 0 ≤ c)
    (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖)
    (N : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hTail : ∀ n, N < n → ∀ x, ‖T n x‖ ≤ d * ‖x‖) :
    ‖boundedDiagonal T c hc hT - cutoffDiagonal T N‖ ≤ d := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro ψ
  have hs : ‖(boundedDiagonal T c hc hT - cutoffDiagonal T N) ψ‖ ^ 2 ≤
      d ^ 2 * ‖ψ‖ ^ 2 := by
    apply hasSum_le _
      (hasSum_sectorNormSq ((boundedDiagonal T c hc hT - cutoffDiagonal T N) ψ))
      ((hasSum_sectorNormSq ψ).mul_left (d ^ 2))
    intro n
    rw [ContinuousLinearMap.sub_apply]
    change ‖boundedDiagonal T c hc hT ψ n - cutoffDiagonal T N ψ n‖ ^ 2 ≤
      d ^ 2 * ‖ψ n‖ ^ 2
    by_cases hn : n ≤ N
    · rw [boundedDiagonal_apply, cutoffDiagonal_apply, if_pos hn, sub_self, norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (sq_nonneg d) (sq_nonneg ‖ψ n‖)
    · have hNn : N < n := Nat.lt_of_not_ge hn
      rw [boundedDiagonal_apply, cutoffDiagonal_apply, if_neg hn, sub_zero]
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg (T n (ψ n))) (hTail n hNn (ψ n)) 2
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hd (norm_nonneg ψ))
  simpa only [← pow_two, mul_pow] using hs

theorem boundedDiagonal_isCompact_of_tail
    [∀ n, FiniteDimensional ℂ (H n)]
    (T : ∀ n, H n →L[ℂ] H n) (c : ℝ) (hc : 0 ≤ c)
    (hT : ∀ n x, ‖T n x‖ ≤ c * ‖x‖)
    (d : ℕ → ℝ) (hd : ∀ N, 0 ≤ d N)
    (hTail : ∀ N n, N < n → ∀ x, ‖T n x‖ ≤ d N * ‖x‖)
    (hd0 : Tendsto d atTop (𝓝 0)) :
    IsCompactOperator (boundedDiagonal T c hc hT) := by
  apply isCompactOperator_of_tendsto (l := atTop)
    (F := fun N => cutoffDiagonal T N) (f := boundedDiagonal T c hc hT)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (g := d)
    · exact fun N => norm_nonneg _
    · intro N
      rw [norm_sub_rev]
      exact boundedDiagonal_sub_cutoff_norm_le T c hc hT N (d N) (hd N) (hTail N)
    · exact hd0
  · exact Filter.Eventually.of_forall (cutoffDiagonal_isCompact T)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCompactDiagonal
