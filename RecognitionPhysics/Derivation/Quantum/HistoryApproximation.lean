import RecognitionPhysics.Derivation.Quantum.HistoryFiniteObservables

/-!
# Approximating observables

The approximation result applies to observables in the specified
space and with the topology given in its statement.
-/

namespace RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
noncomputable section
open scoped InnerProductSpace
open Filter

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1))

theorem projection_single_of_le {k n : ℕ} (h : k ≤ n) (x : Innovation H V k) :
    stageProjection H V n (lp.single 2 k x) = lp.single 2 k x := by
  obtain ⟨y, hy⟩ := stage_range_monotone H V h (single_mem_stage H V k x)
  change stage H V n y = lp.single 2 k x at hy
  rw [← hy]
  exact corner_apply_stage H V n (ContinuousLinearMap.id ℂ (H n)) y

theorem projection_single_of_lt {k n : ℕ} (h : n < k) (x : Innovation H V k) :
    stageProjection H V n (lp.single 2 k x) = 0 := by
  have hb : backward (stage H V n) (lp.single 2 k x) = 0 := by
    apply ext_inner_left ℂ
    intro y
    rw [backward, ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right]
    change inner ℂ (stage H V n y k) x = inner ℂ y 0
    rw [stage_above H V n y k h, inner_zero_left, inner_zero_right]
  change stage H V n (backward (stage H V n) (lp.single 2 k x)) = 0
  rw [hb, map_zero]

theorem stageProjection_eq_sum (n : ℕ) (x : Carrier H V) :
    stageProjection H V n x = ∑ k ∈ Finset.range (n + 1), lp.single 2 k (x k) := by
  classical
  calc
    stageProjection H V n x = ∑' k, stageProjection H V n (lp.single 2 k (x k)) :=
      ((lp.hasSum_single ENNReal.ofNat_ne_top x).mapL (stageProjection H V n)).tsum_eq.symm
    _ = ∑ k ∈ Finset.range (n + 1), stageProjection H V n (lp.single 2 k (x k)) :=
      tsum_eq_sum fun k hk => projection_single_of_lt H V (by
        have : ¬ k < n + 1 := fun hk' => hk (Finset.mem_range.mpr hk')
        omega) (x k)
    _ = ∑ k ∈ Finset.range (n + 1), lp.single 2 k (x k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact projection_single_of_le H V (by have := Finset.mem_range.mp hk; omega) (x k)

theorem stageProjection_tendsto (x : Carrier H V) :
    Tendsto (fun n => stageProjection H V n x) atTop (nhds x) := by
  simp_rw [stageProjection_eq_sum]
  exact (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

theorem finite_matrix_elements_tendsto (A : Carrier H V →L[ℂ] Carrier H V)
    (x y : Carrier H V) :
    Tendsto (fun n => inner ℂ (stageProjection H V n x)
      (A (stageProjection H V n y))) atTop (nhds (inner ℂ x (A y))) :=
  (stageProjection_tendsto H V x).inner
    (A.continuous.tendsto _ |>.comp (stageProjection_tendsto H V y))

end
end RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
