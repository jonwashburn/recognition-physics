import RecognitionPhysics.Physics.Gravity.ContractedBianchi

namespace RecognitionPhysics.Physics.Gravity.EinsteinConservation

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open ContractedBianchi CurvatureContraction

def diagonal (F : Coord → ℝ) (x : Coord) (i j : Fin 4) := if i = j then F x else 0

theorem diagonal_smooth {F : Coord → ℝ} (h : ContDiff ℝ ∞ F) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun y => diagonal F y i j) := by
  unfold diagonal
  by_cases he : i = j
  · simpa only [if_pos he] using h
  · simp only [if_neg he, contDiff_const]

variable (g : SmoothMetric)

theorem divergence_diagonal (F : Coord → ℝ) (x : Coord) (k : Fin 4) :
    divergence g (diagonal F) x k = partialDeriv k F x := by
  have hp (i : Fin 4) : partialDeriv i (fun y => diagonal F y i k) x =
      if i = k then partialDeriv k F x else 0 := by
    by_cases he : i = k
    · subst i; simp [diagonal]
    · simp [diagonal, he]
  unfold divergence cov
  simp only [hp]
  simp [diagonal, mul_ite]

theorem divergence_sub {S T : Coord → Fin 4 → Fin 4 → ℝ}
    (hs : ∀ i j, ContDiff ℝ ∞ (fun x => S x i j))
    (ht : ∀ i j, ContDiff ℝ ∞ (fun x => T x i j)) (x : Coord) (k : Fin 4) :
    divergence g (fun y i j => S y i j - T y i j) x k =
      divergence g S x k - divergence g T x k := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cov, partialDeriv_sub i ((hs i k).differentiable (by simp) x)
    ((ht i k).differentiable (by simp) x), mul_sub, Finset.sum_sub_distrib]
  ring

def mixedEinstein (x : Coord) (b j : Fin 4) := ∑ l, g.inv x b l * einstein g x l j

theorem contraction (x : Coord) (b j : Fin 4) :
    (∑ l, g.inv x b l * g.val x l j) = if b = j then 1 else 0 := by
  rw [← Matrix.mul_apply, g.inv_mul, Matrix.one_apply]

theorem split :
    mixedEinstein g = (fun y i j => mixedRicci g y i j -
      diagonal (fun z => 1 / 2 * ricciScalar g z) y i j) := by
  funext x i j
  rw [mixedEinstein, mixed_entry]
  change (∑ l, g.inv x i l * (ricci g x l j - 1 / 2 * ricciScalar g x * g.val x l j)) = _
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (g.inv x i _) (1 / 2 * ricciScalar g x),
    ← Finset.mul_sum, contraction, diagonal, mul_ite, mul_one, mul_zero]

/-- The covariant divergence of the public Einstein tensor after raising one index. -/
theorem contracted_bianchi (x : Coord) (k : Fin 4) :
    divergence g (mixedEinstein g) x k = 0 := by
  have h : ContDiff ℝ ∞ (fun z => 1 / 2 * ricciScalar g z) :=
    contDiff_const.mul (ricciScalar_smooth g)
  rw [split, divergence_sub g (mixed_smooth g) (diagonal_smooth h),
    divergence_diagonal, partialDeriv_const_mul k _ ((ricciScalar_smooth g).differentiable
      (by simp) x), ricci_divergence]
  ring

end

end RecognitionPhysics.Physics.Gravity.EinsteinConservation
