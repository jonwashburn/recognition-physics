import Mathlib
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.AlphaDerivation

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace U1Normalization

open Constants.AlphaDerivation

def cube_cycle_rank : ℕ := cube_edges D - cube_vertices D + 1

theorem cube_cycle_rank_eq_5 : cube_cycle_rank = 5 := by
  unfold cube_cycle_rank cube_edges cube_vertices D; decide

theorem gauge_dof_via_faces : cube_faces D - 1 = cube_cycle_rank := by
  rw [cube_cycle_rank_eq_5]; unfold cube_faces D; decide

def gauge_redundancy : ℕ := cube_vertices D - 1

theorem gauge_redundancy_eq_7 : gauge_redundancy = 7 := by
  unfold gauge_redundancy cube_vertices D; decide

theorem physical_link_dof_eq_cycle_rank :
    cube_edges D - gauge_redundancy = cube_cycle_rank := by
  rw [gauge_redundancy_eq_7, cube_cycle_rank_eq_5]; unfold cube_edges D; decide

theorem seed_channel_count : passive_field_edges D = 11 := passive_edges_at_D3

theorem seed_channel_count_ne_gauge_dof :
    passive_field_edges D ≠ cube_cycle_rank := by
  rw [seed_channel_count, cube_cycle_rank_eq_5]; norm_num

noncomputable def gauge_invariant_seed : ℝ := 4 * Real.pi * (cube_cycle_rank : ℝ)

theorem gauge_invariant_seed_eq_20pi : gauge_invariant_seed = 20 * Real.pi := by
  unfold gauge_invariant_seed
  rw [cube_cycle_rank_eq_5]
  push_cast
  ring

end U1Normalization
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
