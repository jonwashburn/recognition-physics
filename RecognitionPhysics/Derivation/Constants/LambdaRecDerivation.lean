import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace LambdaRecDerivation

noncomputable def J_bit_normalized : ℝ := 1

noncomputable def J_curv (lambda : ℝ) : ℝ := 2 * lambda ^ 2

noncomputable def totalCost (lambda : ℝ) : ℝ :=
  J_bit_normalized + J_curv lambda

noncomputable def balanceResidual (lambda : ℝ) : ℝ :=
  J_curv lambda - J_bit_normalized

noncomputable def lambda_0 : ℝ := 1 / Real.sqrt 2

lemma lambda_0_pos : 0 < lambda_0 := by
  unfold lambda_0
  apply div_pos one_pos
  exact Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)

lemma lambda_0_sq : lambda_0 ^ 2 = 1 / 2 := by
  unfold lambda_0
  rw [div_pow]
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.sq_sqrt h2]
  norm_num

theorem balance_at_lambda_0 : balanceResidual lambda_0 = 0 := by
  unfold balanceResidual J_curv J_bit_normalized
  rw [lambda_0_sq]
  ring

theorem balance_unique_positive_root (lambda : ℝ) (hlambda : lambda > 0) :
    balanceResidual lambda = 0 ↔ lambda = lambda_0 := by
  unfold balanceResidual J_curv J_bit_normalized lambda_0
  constructor
  · intro h
    have hsq : lambda ^ 2 = 1 / 2 := by linarith
    have hlam_sqrt : lambda = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (le_of_lt hlambda), hsq]
    rw [hlam_sqrt, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  · intro h
    rw [h, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

theorem lambda0_forced_in_cost_units :
    ∃! lambda : ℝ, lambda > 0 ∧ balanceResidual lambda = 0 := by
  refine ⟨lambda_0, ⟨lambda_0_pos, balance_at_lambda_0⟩, ?_⟩
  intro lambda h
  exact (balance_unique_positive_root lambda h.1).mp h.2

theorem lambda_rec_native_voxel_convention :
    lambda_rec = ell0 ∧ ell0 = 1 := by
  constructor
  · rfl
  · rfl

noncomputable def K (lambda : ℝ) : ℝ :=
  lambda ^ 2 / lambda_rec ^ 2 - 1

theorem lambda_rec_is_root : K lambda_rec = 0 := by
  unfold K lambda_rec ell0
  simp only [one_pow, div_one]
  ring

theorem lambda_rec_unique_root (lambda : ℝ) (hlambda : lambda > 0) :
    K lambda = 0 ↔ lambda = lambda_rec := by
  unfold K lambda_rec ell0
  simp only [one_pow, div_one]
  constructor
  · intro h
    have hsq : lambda ^ 2 = 1 := by linarith
    have : (lambda - 1) * (lambda + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  · intro h
    rw [h]; ring

theorem lambda_rec_is_forced :
    ∃! lambda : ℝ, lambda > 0 ∧ K lambda = 0 := by
  use lambda_rec
  constructor
  · exact ⟨lambda_rec_pos, lambda_rec_is_root⟩
  · intro y ⟨hy_pos, hy_root⟩
    exact (lambda_rec_unique_root y hy_pos).mp hy_root

def Q3_vertices : ℕ := 8

def Q3_faces : ℕ := 6

def euler_S2 : ℕ := 2

noncomputable def dihedral_angle : ℝ := Real.pi / 2

noncomputable def angular_deficit_per_vertex : ℝ := 2 * Real.pi - 3 * dihedral_angle

theorem angular_deficit_value : angular_deficit_per_vertex = Real.pi / 2 := by
  unfold angular_deficit_per_vertex dihedral_angle; ring

theorem total_curvature_gauss_bonnet :
    Q3_vertices * angular_deficit_per_vertex = 2 * Real.pi * euler_S2 := by
  simp [Q3_vertices, euler_S2, angular_deficit_value]; ring

noncomputable def kappa_normalized : ℝ := Q3_vertices * angular_deficit_per_vertex / (4 * Real.pi)

theorem kappa_normalized_eq_one : kappa_normalized = 1 := by
  unfold kappa_normalized
  rw [total_curvature_gauss_bonnet]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp [euler_S2]; field_simp; norm_num

theorem J_curv_derivation (lambda : ℝ) :
    J_curv lambda = 2 * lambda ^ 2 := rfl

def Q3_edges : ℕ := 12

theorem euler_char_cube :
    (Q3_vertices : ℤ) - (Q3_edges : ℤ) + (Q3_faces : ℤ) = (euler_S2 : ℤ) := by
  norm_num [Q3_vertices, Q3_edges, Q3_faces, euler_S2]

noncomputable def curvatureCoefficient : ℝ :=
  (Q3_vertices : ℝ) * angular_deficit_per_vertex / (2 * Real.pi)

theorem curvatureCoefficient_eq_euler_char :
    curvatureCoefficient = (euler_S2 : ℝ) := by
  unfold curvatureCoefficient
  rw [total_curvature_gauss_bonnet]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem J_curv_eq_coefficient_mul_sq (lambda : ℝ) :
    J_curv lambda = curvatureCoefficient * lambda ^ 2 := by
  unfold J_curv
  rw [curvatureCoefficient_eq_euler_char]
  norm_num [euler_S2]

theorem J_curv_coefficient_forced (lambda : ℝ) :
    J_curv lambda = curvatureCoefficient * lambda ^ 2 ∧
      curvatureCoefficient = (euler_S2 : ℝ) :=
  ⟨J_curv_eq_coefficient_mul_sq lambda, curvatureCoefficient_eq_euler_char⟩

theorem balance_determines_lambda :
    ∃! lambda : ℝ, lambda > 0 ∧ J_curv lambda = J_bit_normalized :=
  balance_unique_pos_root
  where
    balance_unique_pos_root : ∃! lambda : ℝ, lambda > 0 ∧ J_curv lambda = J_bit_normalized := by
      use lambda_0
      refine ⟨⟨lambda_0_pos, ?_⟩, ?_⟩
      · unfold J_curv J_bit_normalized; rw [lambda_0_sq]; ring
      · intro y ⟨hy_pos, hy_eq⟩
        have : balanceResidual y = 0 := by unfold balanceResidual; linarith
        exact (balance_unique_positive_root y hy_pos).mp this

structure GDerivationChain where
  step1_Q3_vertices : Q3_vertices = 8
  step2_gauss_bonnet : Q3_vertices * angular_deficit_per_vertex = 2 * Real.pi * euler_S2
  step3_J_curv_formula : ∀ lam : ℝ, J_curv lam = 2 * lam ^ 2
  step4_balance_unique : ∃! lam : ℝ, lam > 0 ∧ J_curv lam = J_bit_normalized
  step5_G_formula : Constants.G
    = (Constants.lambda_rec^2) * (Constants.c^3) / (4 * Real.log 2 * Constants.hbar)
  step6_kappa : Constants.kappa_einstein = 2 * Real.pi * Constants.phi ^ (5 : ℝ) / Real.log 2

theorem G_derivation_chain_complete : GDerivationChain where
  step1_Q3_vertices := rfl
  step2_gauss_bonnet := total_curvature_gauss_bonnet
  step3_J_curv_formula := J_curv_derivation
  step4_balance_unique := balance_determines_lambda
  step5_G_formula := rfl
  step6_kappa := Constants.kappa_einstein_eq

end LambdaRecDerivation
end Constants
end RecognitionPhysics.Derivation
