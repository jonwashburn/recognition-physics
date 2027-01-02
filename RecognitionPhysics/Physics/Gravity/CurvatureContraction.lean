import RecognitionPhysics.Physics.Gravity.CyclicDerivative

namespace RecognitionPhysics.Physics.Gravity.CurvatureContraction

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CoordinateMatrices ConnectionCurvature RaisedCurvature CyclicDerivative

variable (g : SmoothMetric)

theorem covR_plane (k i j : Fin 4) (x : Coord) (a b : Fin 4) :
    covR g k j i x a b = -covR g k i j x a b := by
  have hs : upperPart g k j i x = -upperPart g k i j x := by
    unfold upperPart ConnectionCurvature.exterior
    rw [show curvature g j i = (fun y => -curvature g i j y) from funext (swap g i j), d_neg]
    noncomm_ring
  rw [covR, covR, hs, Matrix.neg_apply]
  ring

def mixedRicci (x : Coord) (b j : Fin 4) := ∑ i, raised g i j x i b

theorem mixed_entry (x : Coord) (b j : Fin 4) :
    mixedRicci g x b j = ∑ l, g.inv x b l * ricci g x l j := by
  simp only [mixedRicci, raised, Matrix.mul_apply, curvature_entry, g.inv_symm_apply x _ b,
    ricci, ricciOf, riemann, Finset.mul_sum, mul_comm (riemannOf g.val _ _ _ _ _)]
  rw [Finset.sum_comm]

theorem mixed_smooth (b j : Fin 4) : ContDiff ℝ ∞ (fun x => mixedRicci g x b j) :=
  ContDiff.sum fun i _ => contDiff_matrix_apply (raised_smooth g i j) i b

theorem trace (x : Coord) : (∑ b, mixedRicci g x b b) = ricciScalar g x := by
  simp only [mixed_entry]
  change (∑ b, ∑ l, g.inv x b l * ricci g x l b) = ∑ b, ∑ l, g.inv x b l * ricci g x b l
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ricci_symm g x j i]

/-- Coordinate covariant derivative for one upper and one lower index. -/
def cov (T : Coord → Fin 4 → Fin 4 → ℝ) (k : Fin 4) (x : Coord) (b j : Fin 4) :=
  partialDeriv k (fun y => T y b j) x +
  (∑ l, christoffel g x b k l * T x l j) - ∑ l, christoffel g x l k j * T x b l

theorem contract (k j : Fin 4) (x : Coord) (b : Fin 4) :
    (∑ i, covR g k i j x i b) = cov g (mixedRicci g) k x b j := by
  have hd (i : Fin 4) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => raised g i j y i b) x :=
    (contDiff_matrix_apply (raised_smooth g i j) i b).differentiable (by simp) x
  have h₁ : (∑ i, ∑ l, christoffel g x i k l * raised g i j x l b) =
      ∑ i, correction g k i j x i b := Finset.sum_comm
  have h₂ : (∑ i, ∑ l, raised g i j x i l * christoffel g x b k l) =
      ∑ l, christoffel g x b k l * mixedRicci g x l j := by
    rw [Finset.sum_comm]
    simp only [mixedRicci, Finset.sum_mul, mul_comm (christoffel g x b k _)]
  have h₃ : (∑ i, correction g k j i x i b) =
      -(∑ l, christoffel g x l k j * mixedRicci g x b l) := by
    unfold correction
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mixedRicci, Finset.mul_sum, raised_plane g _ l, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
  have h₄ : (∑ i, d k (raised g i j) x i b) =
      partialDeriv k (fun y => mixedRicci g y b j) x := (partialDeriv_sum k hd).symm
  simp only [covR, upperPart, ← raised_compat]
  simp only [Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, gamma, Matrix.of_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h₁, h₂, h₃, h₄, cov]
  ring

end

end RecognitionPhysics.Physics.Gravity.CurvatureContraction
