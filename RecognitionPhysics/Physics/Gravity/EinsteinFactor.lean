import RecognitionPhysics.Physics.Gravity.EinsteinConservation

namespace RecognitionPhysics.Physics.Gravity.EinsteinFactor

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CurvatureContraction ContractedBianchi EinsteinConservation

theorem constant_of_partials {F : Coord → ℝ} (hF : Differentiable ℝ F)
    (h : ∀ k x, partialDeriv k F x = 0) (x y : Coord) : F x = F y := by
  apply is_const_of_fderiv_eq_zero hF _ x y
  intro z
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ i : Fin 4, v i • (Pi.single i 1 : Coord) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ F z v = 0
  rw [hv, map_sum]
  unfold partialDeriv at h
  simp only [map_smul, h, smul_zero, Finset.sum_const_zero]

variable (g : SmoothMetric)

/-- Pointwise proportionality of the Ricci tensor to the metric. -/
def Proportional (L : Coord → ℝ) : Prop :=
  ∀ x i j, ricci g x i j = L x * g.val x i j

theorem mixed {L : Coord → ℝ} (h : Proportional g L) :
    mixedRicci g = diagonal L := by
  funext x i j
  simp only [mixed_entry, h x _ j, mul_left_comm (g.inv x i _) (L x), ← Finset.mul_sum,
    contraction, diagonal, mul_ite, mul_one, mul_zero]

theorem scalar {L : Coord → ℝ} (h : Proportional g L) (x : Coord) :
    ricciScalar g x = 4 * L x := by
  rw [← CurvatureContraction.trace, mixed g h]
  simp [diagonal]

theorem einstein_eq {L : Coord → ℝ} (h : Proportional g L) (x : Coord) (i j : Fin 4) :
    einstein g x i j = -(L x) * g.val x i j := by
  change ricci g x i j - 1 / 2 * ricciScalar g x * g.val x i j = _
  rw [h x i j, scalar g h]
  ring

/-- The factor gains smoothness from the metric. It cannot vary across this chart. -/
theorem constant {L : Coord → ℝ} (h : Proportional g L) (x y : Coord) : L x = L y := by
  have hs : L = (fun z => 1 / 4 * ricciScalar g z) := by
    funext z
    rw [scalar g h]
    ring
  have hd : Differentiable ℝ L := by
    rw [hs]
    exact (differentiable_const _).mul ((ricciScalar_smooth g).differentiable (by simp))
  apply constant_of_partials hd _ x y
  intro k z
  have he := ricci_divergence g z k
  rw [mixed g h, divergence_diagonal, show ricciScalar g = (fun v => 4 * L v) from
    funext (scalar g h), partialDeriv_const_mul k 4 (hd z)] at he
  linarith

theorem unique {L : Coord → ℝ} (h : Proportional g L) :
    ∃! c : ℝ, Proportional g (fun _ => c) := by
  refine ⟨L 0, ?_, ?_⟩
  · intro x i j
    rw [h x i j, constant g h x 0]
  · intro c hc
    have he := scalar g hc 0
    rw [scalar g h] at he
    linarith

end

end RecognitionPhysics.Physics.Gravity.EinsteinFactor
