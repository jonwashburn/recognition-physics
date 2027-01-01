import Mathlib
import RecognitionPhysics.Derivation.Foundation.HierarchyEmergence
import RecognitionPhysics.Derivation.Foundation.HierarchyForcing
import RecognitionPhysics.Derivation.Foundation.HierarchyRealization
import RecognitionPhysics.Derivation.Foundation.HierarchyRealizationFromScale
import RecognitionPhysics.Derivation.Foundation.HierarchyRealizationObstruction
import RecognitionPhysics.Derivation.Foundation.PostingExtensivity

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace HierarchyDynamics

open HierarchyEmergence
open HierarchyForcing
open PhiForcing
open PhiForcingDerived

theorem zero_param_forces_unit_coefficients
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmin : max a b = 1) :
    a = 1 ∧ b = 1 :=
  additive_composition_is_minimal a b ha hb hmin

theorem unit_coefficients_give_fibonacci
    (L : UniformScaleLadder)
    (a b : ℕ) (ha : a = 1) (hb : b = 1)
    (hrec : L.levels 2 = (a : ℝ) * L.levels 1 + (b : ℝ) * L.levels 0) :
    L.levels 2 = L.levels 1 + L.levels 0 := by
  have ha_real : (a : ℝ) = 1 := by exact_mod_cast ha
  have hb_real : (b : ℝ) = 1 := by exact_mod_cast hb
  have h1 : (a : ℝ) * L.levels 1 = L.levels 1 := by rw [ha_real, one_mul]
  have h2 : (b : ℝ) * L.levels 0 = L.levels 0 := by rw [hb_real, one_mul]
  linarith

theorem minimal_recurrence_forces_golden_equation
    (L : UniformScaleLadder)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hrec : L.levels 2 = (a : ℝ) * L.levels 1 + (b : ℝ) * L.levels 0)
    (hmin : max a b = 1) :
    L.ratio ^ 2 = L.ratio + 1 := by
  have ⟨ha1, hb1⟩ := zero_param_forces_unit_coefficients a b ha hb hmin
  have hfib := unit_coefficients_give_fibonacci L a b ha1 hb1 hrec
  exact locality_forces_additive_composition L hfib

theorem bridge_T5_T6
    (L : UniformScaleLadder)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hrec : L.levels 2 = (a : ℝ) * L.levels 1 + (b : ℝ) * L.levels 0)
    (hmin : max a b = 1) :
    L.ratio = φ := by
  have ⟨ha1, hb1⟩ := zero_param_forces_unit_coefficients a b ha hb hmin
  have hfib := unit_coefficients_give_fibonacci L a b ha1 hb1 hrec
  exact hierarchy_emergence_forces_phi L hfib

structure LocalBinaryRecurrence where
  ladder : UniformScaleLadder
  coeff_a : ℕ
  coeff_b : ℕ
  coeff_a_pos : 1 ≤ coeff_a
  coeff_b_pos : 1 ≤ coeff_b
  local_recurrence :
    ladder.levels 2 = (coeff_a : ℝ) * ladder.levels 1 +
      (coeff_b : ℝ) * ladder.levels 0

def IsMinimalRecurrence (R : LocalBinaryRecurrence) : Prop :=
  max R.coeff_a R.coeff_b = 1

theorem hierarchy_dynamics_forces_phi (R : LocalBinaryRecurrence)
    (hMin : IsMinimalRecurrence R) :
    R.ladder.ratio = φ :=
  bridge_T5_T6 R.ladder R.coeff_a R.coeff_b
    R.coeff_a_pos R.coeff_b_pos R.local_recurrence hMin

open HierarchyRealization
open HierarchyRealizationFromScale
open HierarchyRealizationObstruction
open PostingExtensivity
open ClosedFramework

theorem bridge_T5_T6_internal
    (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    (realized_to_ladder F H).ratio = PhiForcing.φ :=
  realized_hierarchy_forces_phi F H

theorem bridge_T5_T6_via_posting
    (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    (realized_to_ladder F H).ratio = PhiForcing.φ :=
  posting_extensivity_forces_phi
    (realized_to_ladder F H)
    (realized_additive_closure F H)

theorem bridge_T5_T6_from_realized_closed_scale
    (F : ClosedObservableFramework)
    (H : RealizedClosedScaleModel F) :
    (realized_to_ladder F (toRealizedHierarchy F H)).ratio = PhiForcing.φ :=
  bridge_T5_T6_internal F (toRealizedHierarchy F H)

theorem closedFramework_alone_insufficient_for_bridge :
    ∃ (F : ClosedObservableFramework) (base : F.S),
      (¬ (∀ k,
        F.r (F.T^[k + 2] base) / F.r (F.T^[k + 1] base) =
          F.r (F.T^[k + 1] base) / F.r (F.T^[k] base))) ∧
      (¬ (F.r (F.T^[2] base) = F.r (F.T^[1] base) + F.r base)) :=
  closedFramework_does_not_force_realizedHierarchy_fields

end HierarchyDynamics
end Foundation
end RecognitionPhysics.Derivation
