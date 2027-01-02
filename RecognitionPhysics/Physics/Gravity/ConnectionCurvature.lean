import RecognitionPhysics.Physics.Gravity.CoordinateMatrices

namespace RecognitionPhysics.Physics.Gravity.ConnectionCurvature

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CoordinateMatrices

variable (g : SmoothMetric)

def gamma (k : Fin 4) (x : Coord) : Mat4 := Matrix.of fun a b => christoffel g x a k b

theorem gamma_smooth (k : Fin 4) : ContDiff ℝ ∞ (gamma g k) :=
  contDiff_of_matrix_apply fun a b => christoffel_smooth g a k b

/-- Curvature matrices, with the last two indices selecting the coordinate plane. -/
def curvature (i j : Fin 4) (x : Coord) : Mat4 :=
  d i (gamma g j) x - d j (gamma g i) x +
    (gamma g i x * gamma g j x - gamma g j x * gamma g i x)

theorem curvature_entry (i j : Fin 4) (x : Coord) (a b : Fin 4) :
    curvature g i j x a b = riemann g x a b i j := by
  simp only [curvature, d, gamma, christoffel, riemann, riemannOf, Matrix.of_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Finset.sum_sub_distrib]

theorem curvature_smooth (i j : Fin 4) : ContDiff ℝ ∞ (curvature g i j) := by
  apply contDiff_of_matrix_apply
  intro a b
  simp only [curvature_entry]
  exact riemann_smooth g a b i j

theorem swap (i j : Fin 4) (x : Coord) :
    curvature g j i x = -curvature g i j x := by
  unfold curvature
  abel

def exterior (k i j : Fin 4) (x : Coord) : Mat4 :=
  d k (curvature g i j) x +
    (gamma g k x * curvature g i j x - curvature g i j x * gamma g k x)

theorem derivative (k i j : Fin 4) (x : Coord) :
    d k (curvature g i j) x =
      d k (d i (gamma g j)) x - d k (d j (gamma g i)) x +
      ((d k (gamma g i) x * gamma g j x + gamma g i x * d k (gamma g j) x) -
       (d k (gamma g j) x * gamma g i x + gamma g j x * d k (gamma g i) x)) := by
  have h := gamma_smooth g
  unfold curvature
  rw [d_add k x ((d_smooth i (h j)).sub (d_smooth j (h i)))
    ((mul_smooth (h i) (h j)).sub (mul_smooth (h j) (h i))),
    d_sub k x (d_smooth i (h j)) (d_smooth j (h i)),
    d_sub k x (mul_smooth (h i) (h j)) (mul_smooth (h j) (h i)),
    d_mul k x (h i) (h j), d_mul k x (h j) (h i)]

theorem exterior_cyclic (k i j : Fin 4) (x : Coord) :
    exterior g k i j x + exterior g i j k x + exterior g j k i x = 0 := by
  simp only [exterior, derivative]
  rw [commute k x i (gamma_smooth g j), commute i x j (gamma_smooth g k),
    commute j x k (gamma_smooth g i)]
  unfold curvature
  noncomm_ring

end

end RecognitionPhysics.Physics.Gravity.ConnectionCurvature
