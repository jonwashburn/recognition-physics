import Mathlib
import RecognitionPhysics.Derivation.Constants.LambdaRecDerivation

namespace RecognitionPhysics.Derivation
namespace Constants
namespace LambdaRecApproxRootStability

open LambdaRecDerivation (lambda_rec_is_forced lambda_rec_is_root)

private theorem dist_to_forced_root
    (eps : ℝ) (z : ℝ) (hz : 0 < z) (hzK : |LambdaRecDerivation.K z| ≤ eps)
    (lam : ℝ) (_hlam_pos : 0 < lam) (_hlam_K : LambdaRecDerivation.K lam = 0)
    (hlam_eq : lam = lambda_rec) :
    |z - lam| ≤ eps := by
  have hrec1 : lambda_rec = (1 : ℝ) := by
    simp [lambda_rec, ell0]

  have hKsimp : |LambdaRecDerivation.K z| = |z ^ 2 - (1 : ℝ)| := by
    change |z ^ 2 / lambda_rec ^ 2 - 1| = |z ^ 2 - 1|
    rw [hrec1]
    simp
  have hz1 : |z - (1 : ℝ)| ≤ |z ^ 2 - (1 : ℝ)| := by
    have hfactor : |z ^ 2 - (1 : ℝ)| = |z - 1| * (z + 1) := by
      have hdiff : z ^ 2 - (1 : ℝ) = (z - 1) * (z + 1) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < z + 1)]
    have hge : (1 : ℝ) ≤ z + 1 := by linarith
    have hden : 0 < z + 1 := by linarith

    have hrep : |z - (1 : ℝ)| = |z ^ 2 - (1 : ℝ)| / (z + 1) := by
      rw [hfactor]; field_simp [hden.ne']
    rw [hrep]
    exact div_le_self (abs_nonneg _) hge
  have hrewrite : |z - lam| = |z - (1 : ℝ)| := by
    rw [hlam_eq, hrec1]
  calc
    |z - lam| = |z - (1 : ℝ)| := hrewrite
    _ ≤ |z ^ 2 - (1 : ℝ)| := hz1
    _ = |LambdaRecDerivation.K z| := hKsimp.symm
    _ ≤ eps := hzK

theorem approx_K_roots_distance_bound
    (eps : ℝ) (_heps : 0 ≤ eps)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxK : |LambdaRecDerivation.K x| ≤ eps) (hyK : |LambdaRecDerivation.K y| ≤ eps) :
    |x - y| ≤ 2 * eps := by

  obtain ⟨lam, hlam_prop, huniq⟩ := lambda_rec_is_forced
  have hlam_pos : 0 < lam := hlam_prop.1
  have hlam_K : LambdaRecDerivation.K lam = 0 := hlam_prop.2

  have hlam_eq : lam = lambda_rec :=
    (huniq lambda_rec ⟨lambda_rec_pos, lambda_rec_is_root⟩).symm
  have hx_close : |x - lam| ≤ eps :=
    dist_to_forced_root eps x hx hxK lam hlam_pos hlam_K hlam_eq
  have hy_close : |y - lam| ≤ eps :=
    dist_to_forced_root eps y hy hyK lam hlam_pos hlam_K hlam_eq
  calc
    |x - y| ≤ |x - lam| + |lam - y| := abs_sub_le x lam y
    _ = |x - lam| + |y - lam| := by rw [abs_sub_comm lam y]
    _ ≤ eps + eps := add_le_add hx_close hy_close
    _ = 2 * eps := by ring

end LambdaRecApproxRootStability
end Constants
end RecognitionPhysics.Derivation
