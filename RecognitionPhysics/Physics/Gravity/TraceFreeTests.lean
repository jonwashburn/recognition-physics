import RecognitionPhysics.Physics.Gravity.EinsteinFactor

namespace RecognitionPhysics.Physics.Gravity.TraceFreeTests

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open MeasureTheory

def pair (M N : Mat4) := ∑ i, ∑ j, M i j * N i j

theorem pair_smul (M N : Mat4) (c : ℝ) : pair M (c • N) = c * pair M N := by
  simp only [pair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (M _ _) c]

variable (g : SmoothMetric)

def TraceFree (h : CompactSmoothVariation) : Prop := ∀ x, pair (g.val x) (h.val x) = 0

theorem volume_iff (h : CompactSmoothVariation) :
    TraceFree g h ↔ ∀ x, deriv (fun ε => Real.sqrt |(variedMetricRaw g h ε x).det|) 0 = 0 := by
  unfold TraceFree pair
  constructor
  · intro hz x
    rw [(hasDerivAt_variedVol g h x).deriv, hz x, mul_zero]
  · intro hz x
    have he := hz x
    rw [(hasDerivAt_variedVol g h x).deriv] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (g.vol_ne_zero x))

theorem metric_pair (x : Coord) : pair (g.val x) (g.inv x) = 4 := by
  have h (i : Fin 4) : ∑ j, g.val x i j * g.inv x i j = 1 := by
    simp only [g.inv_symm_apply x i _, ← Matrix.mul_apply, g.mul_inv, Matrix.one_apply_eq]
  simp [pair, h]

def testMatrix (a b : Fin 4) (x : Coord) : Mat4 :=
  (Matrix.single a b 1 + Matrix.single b a 1) - (1 / 2 * g.val x a b) • g.inv x

theorem pair_test (a b : Fin 4) (x : Coord) (M : Mat4) :
    pair M (testMatrix g a b x) = M a b + M b a - 1 / 2 * g.val x a b * pair M (g.inv x) := by
  have hs (i j : Fin 4) : pair M (Matrix.single i j 1) = M i j := by
    simp [pair, Matrix.single, ite_and, mul_ite]
  rw [← pair_smul]
  unfold testMatrix
  rw [← hs a b, ← hs b a]
  simp only [pair, Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

def testVariation (a b : Fin 4) (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : CompactSmoothVariation where
  val x := φ x • testMatrix g a b x
  symm x := by
    simp only [testMatrix, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_single, g.inv_symm, add_comm]
  smooth := hs.smul (contDiff_const.sub
    ((contDiff_const.mul (contDiff_matrix_apply g.smooth a b)).smul g.inv_smooth))
  compactSupport := hk.smul_right

theorem test_free (a b : Fin 4) (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : TraceFree g (testVariation g a b φ hs hk) := by
  intro x
  simp only [testVariation, pair_smul, pair_test, metric_pair, g.symm_apply x b a]
  ring

end

end RecognitionPhysics.Physics.Gravity.TraceFreeTests
