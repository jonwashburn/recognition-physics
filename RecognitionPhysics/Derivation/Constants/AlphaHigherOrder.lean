import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaHigherOrder

open Real

noncomputable section

def Q3_vertices : ℕ := 2^3
theorem Q3_vertices_eq : Q3_vertices = 8 := rfl

def Q3_edges : ℕ := 3 * 2^2
theorem Q3_edges_eq : Q3_edges = 12 := rfl

def Q3_faces : ℕ := 2 * 3
theorem Q3_faces_eq : Q3_faces = 6 := rfl

def active_edges : ℕ := 1

def passive_edges : ℕ := Q3_edges - active_edges
theorem passive_edges_eq : passive_edges = 11 := rfl

def wallpaper_groups : ℕ := 17

def face_wallpaper_pairs : ℕ := Q3_faces * wallpaper_groups
theorem face_wallpaper_pairs_eq : face_wallpaper_pairs = 102 := rfl

def curvature_numerator : ℕ := face_wallpaper_pairs + active_edges
theorem curvature_numerator_eq : curvature_numerator = 103 := rfl

def measure_dimension : ℕ := 3 + 1 + 1
theorem measure_dimension_eq : measure_dimension = 5 := rfl

def alpha_seed : ℝ := 4 * π * passive_edges

def f_gap (w8 : ℝ) : ℝ := w8 * Real.log φ where
  φ := (1 + Real.sqrt 5) / 2

def delta_1 : ℝ := -(curvature_numerator : ℝ) / ((face_wallpaper_pairs : ℝ) * π ^ measure_dimension)

theorem delta_1_structure :
    delta_1 = -(curvature_numerator : ℝ) / ((face_wallpaper_pairs : ℝ) * π ^ measure_dimension) :=
  rfl

theorem delta_1_numerator : (curvature_numerator : ℕ) = 103 := curvature_numerator_eq
theorem delta_1_denominator_nat : (face_wallpaper_pairs : ℕ) = 102 := face_wallpaper_pairs_eq
theorem delta_1_power : measure_dimension = 5 := measure_dimension_eq

theorem delta_1_neg : delta_1 < 0 := by
  unfold delta_1
  have hnum : (0 : ℝ) < (curvature_numerator : ℝ) := by
    simp [curvature_numerator, face_wallpaper_pairs, Q3_faces, wallpaper_groups, active_edges]
  have hfwp : (0 : ℝ) < (face_wallpaper_pairs : ℝ) := by
    simp [face_wallpaper_pairs, Q3_faces, wallpaper_groups]
  have hden : (0 : ℝ) < (face_wallpaper_pairs : ℝ) * π ^ measure_dimension :=
    mul_pos hfwp (pow_pos pi_pos _)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

def n_fold_configs (n : ℕ) : ℕ := face_wallpaper_pairs ^ n

theorem n_fold_configs_1 : n_fold_configs 1 = 102 := rfl
theorem n_fold_configs_2 : n_fold_configs 2 = 10404 := by decide

def Q3_aut_order : ℕ := 48

def reduced_configs (n : ℕ) : ℕ := n_fold_configs n / Q3_aut_order + 1

theorem reduced_configs_2 : reduced_configs 2 = 217 := by decide

def half_period_dim : ℕ := measure_dimension
theorem half_period_dim_eq : half_period_dim = 5 := rfl

def Z2_sectors : ℕ := 2 ^ half_period_dim
theorem Z2_sectors_eq : Z2_sectors = 32 := by decide

def VoxelSeamCorrection (n : ℕ) : Type :=
  Fin (n_fold_configs n) → ℝ

def delta_n (n : ℕ) (weights : VoxelSeamCorrection n) : ℝ :=
  ∑ i : Fin (n_fold_configs n), weights i

def partial_alpha (alpha_s f_g : ℝ) (deltas : ℕ → ℝ) (N : ℕ) : ℝ :=
  alpha_s - f_g + (Finset.range N).sum (fun n => deltas (n + 1))

def CODATA_alpha_inv : ℝ := 137.035999206

structure AlphaPrecisionHypothesis where
  deltas : ℕ → ℝ
  delta_1_matches : deltas 1 = delta_1
  converges_to_CODATA : Filter.Tendsto
    (fun N => partial_alpha alpha_seed (deltas 1) deltas N) Filter.atTop
    (nhds CODATA_alpha_inv)

def additive_residual (w8_val : ℝ) : ℝ :=
  CODATA_alpha_inv - (alpha_seed - f_gap w8_val + delta_1)

def exponential_residual (w8_val : ℝ) : ℝ :=
  alpha_seed * Real.exp (-(f_gap w8_val) / alpha_seed) - CODATA_alpha_inv

theorem exp_minus_add_pos
    (w8_val : ℝ)
    (h_add : alpha_seed - f_gap w8_val + delta_1 < CODATA_alpha_inv)
    (h_exp : CODATA_alpha_inv < alpha_seed * Real.exp (-(f_gap w8_val) / alpha_seed)) :
    0 < alpha_seed * Real.exp (-(f_gap w8_val) / alpha_seed) -
      (alpha_seed - f_gap w8_val + delta_1) := by
  linarith

structure AlphaFrameworkCert where
  cube_faces : Q3_faces = 6
  cube_edges : Q3_edges = 12
  passive : passive_edges = 11
  wallpaper : wallpaper_groups = 17
  fw_pairs : face_wallpaper_pairs = 102
  curv_num : curvature_numerator = 103
  meas_dim : measure_dimension = 5
  delta_1_is_ratio : delta_1 = -(curvature_numerator : ℝ) / ((face_wallpaper_pairs : ℝ) * π ^ measure_dimension)
  n2_configs : n_fold_configs 2 = 10404
  n2_reduced : reduced_configs 2 = 217
  z2_sectors : Z2_sectors = 32

def alphaFramework : AlphaFrameworkCert where
  cube_faces := Q3_faces_eq
  cube_edges := Q3_edges_eq
  passive := passive_edges_eq
  wallpaper := rfl
  fw_pairs := face_wallpaper_pairs_eq
  curv_num := curvature_numerator_eq
  meas_dim := measure_dimension_eq
  delta_1_is_ratio := delta_1_structure
  n2_configs := n_fold_configs_2
  n2_reduced := reduced_configs_2
  z2_sectors := Z2_sectors_eq

end

end AlphaHigherOrder
end Constants
end RecognitionPhysics.Derivation
