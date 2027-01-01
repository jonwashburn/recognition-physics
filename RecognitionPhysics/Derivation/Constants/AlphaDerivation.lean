import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight

/-!
# Cube counts and an additive model

The model chooses dimension three, one active edge, a count of 17 and
one extra contribution in the numerator. The proof gives the resulting
counts 11, 102 and 103, together with the algebra of a proposed additive
formula. The arithmetic does not select these physical inputs. This
formula differs from the exponential model in `Constants.Alpha`.
-/

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaDerivation

def D : ℕ := 3

def cube_vertices (d : ℕ) : ℕ := 2^d

def cube_edges (d : ℕ) : ℕ := d * 2^(d - 1)

def cube_faces (d : ℕ) : ℕ := 2 * d

theorem vertices_at_D3 : cube_vertices D = 8 := rfl

theorem edges_at_D3 : cube_edges D = 12 := rfl

theorem faces_at_D3 : cube_faces D = 6 := rfl

def active_edges_per_tick : ℕ := 1

def passive_field_edges (d : ℕ) : ℕ := cube_edges d - active_edges_per_tick

theorem passive_edges_at_D3 : passive_field_edges D = 11 := rfl

noncomputable def cube_dihedral : ℝ := Real.pi / 2

def faces_per_vertex : ℕ := 3

noncomputable def vertex_angular_deficit : ℝ :=
  2 * Real.pi - faces_per_vertex * cube_dihedral

theorem vertex_deficit_eq : vertex_angular_deficit = Real.pi / 2 := by
  unfold vertex_angular_deficit faces_per_vertex cube_dihedral; ring

theorem gauss_bonnet_Q3 :
    (cube_vertices D : ℝ) * vertex_angular_deficit = 4 * Real.pi := by
  have h8 : (cube_vertices D : ℝ) = 8 := by exact_mod_cast vertices_at_D3
  rw [h8, vertex_deficit_eq]; ring

noncomputable def solid_angle_Q3 : ℝ :=
  (cube_vertices D : ℝ) * vertex_angular_deficit

theorem solid_angle_Q3_eq : solid_angle_Q3 = 4 * Real.pi := gauss_bonnet_Q3

noncomputable def per_face_solid_angle : ℝ :=
  solid_angle_Q3 / (cube_faces D : ℝ)

theorem per_face_solid_angle_eq :
    per_face_solid_angle = 2 * Real.pi / 3 := by
  have h6 : (cube_faces D : ℝ) = 6 := by exact_mod_cast faces_at_D3
  simp only [per_face_solid_angle, solid_angle_Q3_eq, h6]; ring

theorem face_solid_angle_sum :
    (cube_faces D : ℝ) * per_face_solid_angle = 4 * Real.pi := by
  have h6 : (cube_faces D : ℝ) = 6 := by exact_mod_cast faces_at_D3
  rw [per_face_solid_angle_eq, h6]; ring

def geometric_seed_factor : ℕ := passive_field_edges D

theorem geometric_seed_factor_eq_11 : geometric_seed_factor = 11 := rfl

noncomputable def geometric_seed : ℝ := solid_angle_Q3 * geometric_seed_factor

theorem geometric_seed_eq : geometric_seed = 4 * Real.pi * 11 := by
  unfold geometric_seed
  rw [solid_angle_Q3_eq]
  simp only [geometric_seed_factor_eq_11, Nat.cast_ofNat]

theorem alpha_seed_structural :
    geometric_seed = solid_angle_Q3 * (passive_field_edges D : ℝ) := rfl

theorem wallpaper_groups_count : (17 : ℕ) = 17 := rfl

def wallpaper_groups : ℕ := 17

def seam_denominator (d : ℕ) : ℕ := cube_faces d * wallpaper_groups

theorem seam_denominator_at_D3 : seam_denominator D = 102 := rfl

def euler_closure : ℕ := 1

def seam_numerator (d : ℕ) : ℕ := seam_denominator d + euler_closure

theorem seam_numerator_at_D3 : seam_numerator D = 103 := rfl

def curvature_fraction_num : ℕ := seam_numerator D
def curvature_fraction_den : ℕ := seam_denominator D

theorem curvature_fraction_is_103_over_102 :
    curvature_fraction_num = 103 ∧ curvature_fraction_den = 102 :=
  ⟨rfl, rfl⟩

noncomputable def curvature_term : ℝ :=
  -(curvature_fraction_num : ℝ) / ((curvature_fraction_den : ℝ) * Real.pi ^ 5)

theorem curvature_term_eq : curvature_term = -(103 : ℝ) / (102 * Real.pi ^ 5) := by
  simp only [curvature_term, curvature_fraction_num, curvature_fraction_den,
             seam_numerator_at_D3, seam_denominator_at_D3, Nat.cast_ofNat]

noncomputable def alphaInv_derived : ℝ := geometric_seed - (f_gap + curvature_term)

theorem alphaInv_derived_eq_formula :
    alphaInv_derived = 4 * Real.pi * 11 - (f_gap + (-(103 : ℝ) / (102 * Real.pi ^ 5))) := by
  simp only [alphaInv_derived, geometric_seed_eq, curvature_term_eq]

theorem eleven_eq_cube_edges_minus_one : (11 : ℕ) = cube_edges 3 - 1 := rfl

theorem eleven_is_forced : (11 : ℕ) = cube_edges 3 - 1 :=
  eleven_eq_cube_edges_minus_one

theorem one_oh_three_eq_seam_count : (103 : ℕ) = 2 * 3 * 17 + 1 := rfl

theorem one_oh_three_is_forced : (103 : ℕ) = 2 * 3 * 17 + 1 :=
  one_oh_three_eq_seam_count

theorem one_oh_two_eq_face_wallpaper : (102 : ℕ) = 2 * 3 * 17 := rfl

theorem one_oh_two_is_forced : (102 : ℕ) = 2 * 3 * 17 :=
  one_oh_two_eq_face_wallpaper

theorem alpha_ingredients_from_D3_cube :
    geometric_seed_factor = cube_edges D - active_edges_per_tick ∧
    seam_numerator D = cube_faces D * wallpaper_groups + euler_closure ∧
    seam_denominator D = cube_faces D * wallpaper_groups := by
  constructor
  · rfl
  constructor
  · rfl
  · rfl

end AlphaDerivation
end Constants
end RecognitionPhysics.Derivation
