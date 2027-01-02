import RecognitionPhysics.Derivation.Quantum.QubitQuadratic

/-!
# The exact second coefficient of the qubit error envelope

A single density limits all decoders of the same channel. Consequently
both scores constrain its eigenvalue difference. The binary family
matches the resulting upper bound through order two. No output size
or Kraus count is fixed across channels.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]


open WeakSignal Filter Topology

theorem quadratic_bounds {D η : ℝ} (hp : 0 ≤ η) (hs : η ≤ 1/2)
    (he : |1-D| = η*cosine) :
    3/4-η/8-5*η^2/64-η^3/8 ≤ optimum D ∧
    optimum D ≤ 3/4-η/8-5*η^2/64+7*η^3/40 := by
  have hk : |1-D| ≤ cosine := by rw [he];exact mul_le_of_le_one_left cosine_pos.le (by linarith)
  have hu : |1-D| ≤ 1 := by nlinarith [cosine_sq]
  constructor
  · apply le_trans _ (optimum_bounds hu).1
    rw [envelope,if_pos hk,he,mul_div_cancel_right₀ _ cosine_pos.ne']
    exact (quadratic_binary hp hs).trans (le_max_right _ _)
  apply (optimum_lub hu).2
  rw [he]
  intro u hu'
  obtain ⟨A,O,fa,fo,da,dO,K,ha,rfl⟩ := hu'
  exact quadratic_cost hp hs ha

def second (q : ℝ) : ℝ := tangent q - 5*q^2/32

theorem remainder {D : ℝ} (hs : |1-D| ≤ cosine/2) :
    |optimum D - second (|1-D|)| ≤ |1-D|^3/2 := by
  let η := |1-D|/cosine
  have hp : 0 ≤ η := div_nonneg (abs_nonneg _) cosine_pos.le
  have hs' : η ≤ 1/2 := (div_le_iff₀ cosine_pos).mpr (by linarith only [hs])
  have he : |1-D| = η*cosine := (div_mul_cancel₀ _ cosine_pos.ne').symm
  obtain ⟨hl,hu⟩ := quadratic_bounds hp hs' he
  have hc : 7/10 ≤ cosine := by nlinarith [cosine_pos,cosine_sq]
  have h3 : 7/10*η^3 ≤ cosine*η^3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hp _)
  have he' : second (η*cosine) = 3/4-η/8-5*η^2/64 := by
    rw [second,tangent,mul_left_comm,cosine_sq,mul_pow,show cosine^2 = 1/2 from (sq _).trans cosine_sq]
    ring
  rw [he,he',mul_pow,show cosine^3 = 1/2*cosine by rw [pow_succ,sq,cosine_sq]]
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h3,pow_nonneg hp 3]

theorem full_remainder {q : ℝ} (hp : 0 ≤ q) (hs : q ≤ cosine/2) :
    |fullOptimum (1-q) - second q| ≤ q^3/2 := by
  have he : |1-(1-q)| = q := by rw [sub_sub_cancel, abs_of_nonneg hp]
  have h := remainder (he.le.trans hs)
  rwa [optimum_eq,he] at h

theorem coefficient {g : ℝ → ℝ}
    (h : ∀ q, 0 ≤ q → q ≤ cosine/2 → |g q - second q| ≤ q^3/2) :
    Tendsto (fun q => (tangent q - g q)/q^2) (𝓝[>] 0) (𝓝 (5/32)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos cosine_pos) he)] with q hq
  obtain ⟨hp,hu⟩ := hq
  obtain ⟨hh,he'⟩ := lt_min_iff.mp hu
  have hb := h q hp.le hh.le
  rw [second,abs_le] at hb
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (pow_pos hp 2),div_lt_iff₀ (pow_pos hp 2)]
  constructor <;> linarith only [hb.1,hb.2,mul_lt_mul_of_pos_right he' (pow_pos hp 2),pow_pos hp 3]

theorem full_coefficient :
    Tendsto (fun q => (tangent q - fullOptimum (1-q))/q^2) (𝓝[>] 0) (𝓝 (5/32)) :=
  coefficient (g := fun q => fullOptimum (1-q)) (fun _ h s => full_remainder h s)

theorem restricted_coefficient {D : ℝ → ℝ} (he : ∀ q, 0 < q → |1-D q| = q) :
    Tendsto (fun q => (tangent q - optimum (D q))/q^2) (𝓝[>] 0) (𝓝 (5/32)) := by
  apply Tendsto.congr' _ full_coefficient
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  rw [optimum_eq,he q hq]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
