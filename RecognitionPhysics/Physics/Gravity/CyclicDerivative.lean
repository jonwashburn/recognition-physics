import RecognitionPhysics.Physics.Gravity.RaisedCurvature

namespace RecognitionPhysics.Physics.Gravity.CyclicDerivative

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CoordinateMatrices ConnectionCurvature RaisedCurvature

variable (g : SmoothMetric)

def upperPart (k i j : Fin 4) (x : Coord) :=
  ConnectionCurvature.exterior g k i j x * g.inv x

theorem upper_skew (k i j : Fin 4) (x : Coord) :
    (upperPart g k i j x).transpose = -upperPart g k i j x := by
  have hs : (fun y => (raised g i j y).transpose) = (fun y => -raised g i j y) :=
    funext (raised_skew g i j)
  rw [upperPart, ← raised_compat, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← d_transpose, hs, d_neg, raised_skew, Matrix.neg_mul, Matrix.mul_neg]
  abel

def correction (k i j : Fin 4) (x : Coord) (a b : Fin 4) :=
  ∑ l, christoffel g x l k i * raised g l j x a b

theorem correction_symm (k i j : Fin 4) (x : Coord) (a b : Fin 4) :
    correction g k i j x a b = correction g i k j x a b := by
  simp only [correction, christoffel_symm g x _ k i]

theorem correction_skew (k i j : Fin 4) (x : Coord) (a b : Fin 4) :
    correction g k i j x b a = -correction g k i j x a b := by
  have hs (l) : raised g l j x b a = -raised g l j x a b :=
    congrArg (fun M : Mat4 => M a b) (raised_skew g l j x)
  simp only [correction, hs, mul_neg, Finset.sum_neg_distrib]

/-- Covariant derivative of the curvature with both of its first indices raised.
    Antisymmetry of the plane accounts for the plus sign in the last term. -/
def covR (k i j : Fin 4) (x : Coord) (a b : Fin 4) :=
  upperPart g k i j x a b - correction g k i j x a b + correction g k j i x a b

theorem covR_skew (k i j : Fin 4) (x : Coord) (a b : Fin 4) :
    covR g k i j x b a = -covR g k i j x a b := by
  have hs : upperPart g k i j x b a = -upperPart g k i j x a b :=
    congrArg (fun M : Mat4 => M a b) (upper_skew g k i j x)
  simp only [covR, hs, correction_skew g k _ _ x a b]
  ring

theorem bianchi (k i j : Fin 4) (x : Coord) (a b : Fin 4) :
    covR g k i j x a b + covR g i j k x a b + covR g j k i x a b = 0 := by
  have hu : upperPart g k i j x + upperPart g i j k x + upperPart g j k i x = 0 := by
    rw [upperPart, upperPart, upperPart, ← Matrix.add_mul, ← Matrix.add_mul,
      exterior_cyclic, Matrix.zero_mul]
  have he := congrArg (fun M : Mat4 => M a b) hu
  simp only [Matrix.add_apply, Matrix.zero_apply] at he
  unfold covR
  rw [correction_symm g k i j, correction_symm g i j k, correction_symm g j k i]
  linarith

end

end RecognitionPhysics.Physics.Gravity.CyclicDerivative
