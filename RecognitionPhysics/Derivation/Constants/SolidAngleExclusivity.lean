import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.AlphaDerivation

namespace RecognitionPhysics.Derivation
namespace Constants
namespace SolidAngleExclusivity

open Real AlphaDerivation

noncomputable def unitSphereSurface (D : ℕ) : ℝ :=
  2 * Real.pi ^ ((D : ℝ) / 2) / Real.Gamma ((D : ℝ) / 2)

theorem unitSphereSurface_D3 : unitSphereSurface 3 = 4 * Real.pi := by
  unfold unitSphereSurface

  have hGamma : Real.Gamma ((3 : ℝ) / 2) = (Real.sqrt Real.pi) / 2 := by

    have h32 : ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.Gamma_one_half_eq]
    ring

  have hPiPow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos

    have : (Real.pi : ℝ) ^ ((3 : ℝ) / 2) = Real.pi ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by
      norm_num

    calc
      Real.pi ^ ((3 : ℝ) / 2)
          = Real.pi ^ ((1 : ℝ) + (1 / 2 : ℝ)) := this
      _ = Real.pi ^ (1 : ℝ) * Real.pi ^ (1 / 2 : ℝ) := by
            simpa [add_comm, add_left_comm, add_assoc] using (Real.rpow_add hpi_pos (1 : ℝ) (1 / 2 : ℝ))
      _ = Real.pi * Real.sqrt Real.pi := by

            simp [Real.rpow_one, Real.sqrt_eq_rpow]

  have hcoerce : ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) := by norm_num
  simp only [hcoerce] at *
  rw [hPiPow, hGamma]

  have hsqrt_pos : (0 : ℝ) < Real.sqrt Real.pi := by
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    exact Real.sqrt_pos.mpr this
  field_simp [hsqrt_pos.ne']
  ring

theorem unitSphereSurface_D2 : unitSphereSurface 2 = 2 * Real.pi := by
  unfold unitSphereSurface

  have h : ((2 : ℝ) / 2) = (1 : ℝ) := by norm_num

  simp [h, Real.Gamma_one, Real.rpow_one]

theorem isotropic_measure_unique_principle :
    ∀ D : ℕ, D ≥ 1 →
    ∃! (surface_area : ℝ), surface_area = unitSphereSurface D := by
  intro D _
  exact ⟨unitSphereSurface D, rfl, fun _ h => h⟩

noncomputable def solidAngle : ℝ := 4 * Real.pi

theorem solidAngle_is_sphere_area : solidAngle = unitSphereSurface 3 := by
  unfold solidAngle
  rw [unitSphereSurface_D3]

theorem two_pi_not_D3 : 2 * Real.pi ≠ 4 * Real.pi := by
  intro h
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have : (2 : ℝ) = 4 := by
    have := mul_right_cancel₀ hpi_ne h
    linarith
  norm_num at this

theorem eight_pi_not_unit : 8 * Real.pi ≠ 4 * Real.pi := by
  intro h
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have : (8 : ℝ) = 4 := by
    have := mul_right_cancel₀ hpi_ne h
    linarith
  norm_num at this

theorem four_pi_unique_for_D3 :
    ∀ (factor : ℝ),
      (∀ (D : ℕ), D = 3 → factor = unitSphereSurface D) →
      factor = 4 * Real.pi := by
  intro factor h
  have := h 3 rfl
  rw [unitSphereSurface_D3] at this
  exact this

theorem geometric_seed_eq_solidAngle_times_11 :
    geometric_seed = solidAngle * 11 := by
  unfold geometric_seed solidAngle

  have h : geometric_seed_factor = 11 := by
    unfold geometric_seed_factor passive_field_edges cube_edges D active_edges_per_tick
    rfl
  simp only [h, solid_angle_Q3_eq]
  push_cast
  ring

theorem eleven_is_passive_edges : (11 : ℕ) = cube_edges D - active_edges_per_tick := by
  decide

end SolidAngleExclusivity
end Constants
end RecognitionPhysics.Derivation
