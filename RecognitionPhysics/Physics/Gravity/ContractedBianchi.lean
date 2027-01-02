import RecognitionPhysics.Physics.Gravity.CurvatureContraction

namespace RecognitionPhysics.Physics.Gravity.ContractedBianchi

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CyclicDerivative CurvatureContraction

variable (g : SmoothMetric)

theorem trace_derivative (k : Fin 4) (x : Coord) :
    (∑ j, cov g (mixedRicci g) k x j j) = partialDeriv k (ricciScalar g) x := by
  have h (i : Fin 4) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => mixedRicci g y i i) x :=
    (mixed_smooth g i i).differentiable (by simp) x
  have hs : (∑ j, ∑ l, christoffel g x j k l * mixedRicci g x l j) =
    ∑ j, ∑ l, christoffel g x l k j * mixedRicci g x j l := Finset.sum_comm
  rw [show ricciScalar g = (fun y => ∑ j, mixedRicci g y j j) from
    funext (fun y => (CurvatureContraction.trace g y).symm), partialDeriv_sum k h]
  simp only [cov, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, add_sub_cancel_right]

def divergence (T : Coord → Fin 4 → Fin 4 → ℝ) (x : Coord) (k : Fin 4) :=
  ∑ i, cov g T i x i k

theorem ricci_divergence (x : Coord) (k : Fin 4) :
    partialDeriv k (ricciScalar g) x = 2 * divergence g (mixedRicci g) x k := by
  have he : (∑ j, ∑ i, (covR g k i j x i j + covR g i j k x i j +
      covR g j k i x i j)) = 0 := by simp only [bianchi, Finset.sum_const_zero]
  have hs : (∑ j, ∑ i, covR g i j k x i j) = -divergence g (mixedRicci g) x k := by
    rw [Finset.sum_comm]
    rw [divergence, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [covR_skew g i _ k x _ i, Finset.sum_neg_distrib, contract]
  have ht : (∑ j, ∑ i, covR g j k i x i j) = -divergence g (mixedRicci g) x k := by
    simp only [covR_plane g _ _ k x, Finset.sum_neg_distrib, contract, divergence]
  simp only [Finset.sum_add_distrib] at he
  rw [hs, ht] at he
  simp only [contract, trace_derivative] at he
  linarith

end

end RecognitionPhysics.Physics.Gravity.ContractedBianchi
