import Mathlib

/-!
# A field containing prescribed constants

The formula for the inverse coupling is an input to the generating
set. The countability and membership results do not determine the
physical coupling or validate a numerical value.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace MinimalField

open Cardinal

theorem subfield_closure_countable_of_countable {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure s : Set ℝ).Countable := by
  have hs' : Cardinal.mk s ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr hs)
  have hcard : Cardinal.mk (Subfield.closure s) ≤ ℵ₀ :=
    (Subfield.cardinalMk_closure_le_max s).trans (max_le hs' le_rfl)
  have hcount : Countable (Subfield.closure s) := Cardinal.mk_le_aleph0_iff.mp hcard
  exact Set.countable_coe_iff.mp hcount

theorem subfield_closure_countable_of_finite {s : Set ℝ} (hs : s.Finite) :
    (Subfield.closure s : Set ℝ).Countable :=
  subfield_closure_countable_of_countable hs.countable

noncomputable def w8 : ℝ := 4

noncomputable def alphaInv : ℝ :=
  44 * Real.pi * Real.exp (-(w8) * Real.log Real.goldenRatio / (44 * Real.pi))

noncomputable def rsConstants : Set ℝ :=
  {Real.goldenRatio, Real.pi, Real.exp 1, alphaInv}

noncomputable def rsField : Subfield ℝ :=
  Subfield.closure rsConstants

theorem rsConstants_finite : rsConstants.Finite := by
  unfold rsConstants
  exact (((Set.finite_singleton _).insert _).insert _).insert _

theorem rsConstants_countable : rsConstants.Countable :=
  rsConstants_finite.countable

theorem rsField_countable : (rsField : Set ℝ).Countable :=
  subfield_closure_countable_of_finite rsConstants_finite

theorem rsField_mem_phi : Real.goldenRatio ∈ rsField :=
  Subfield.subset_closure (by unfold rsConstants; simp)

theorem rsField_mem_pi : Real.pi ∈ rsField :=
  Subfield.subset_closure (by unfold rsConstants; simp)

theorem rsField_mem_e : Real.exp 1 ∈ rsField :=
  Subfield.subset_closure (by unfold rsConstants; simp)

theorem rsField_mem_alphaInv : alphaInv ∈ rsField :=
  Subfield.subset_closure (by unfold rsConstants; simp)

theorem rsField_proper : (rsField : Set ℝ) ≠ Set.univ := by
  intro h
  have huniv : (Set.univ : Set ℝ).Countable := h ▸ rsField_countable
  exact Cardinal.not_countable_real huniv

theorem rs_physics_below_continuum :
    (rsField : Set ℝ).Countable
      ∧ Real.goldenRatio ∈ rsField
      ∧ Real.pi ∈ rsField
      ∧ Real.exp 1 ∈ rsField
      ∧ alphaInv ∈ rsField
      ∧ (rsField : Set ℝ) ≠ Set.univ :=
  ⟨rsField_countable, rsField_mem_phi, rsField_mem_pi, rsField_mem_e,
    rsField_mem_alphaInv, rsField_proper⟩

theorem rsField_phi_zpow (n : ℤ) : Real.goldenRatio ^ n ∈ rsField :=
  zpow_mem rsField_mem_phi n

theorem rsField_natCast (n : ℕ) : (n : ℝ) ∈ rsField :=
  natCast_mem rsField n

theorem rsField_eight_tick : (8 : ℝ) ∈ rsField := by
  exact_mod_cast natCast_mem rsField 8

theorem rsField_dimension : (3 : ℝ) ∈ rsField := by
  exact_mod_cast natCast_mem rsField 3

theorem rsField_mass_ladder {y : ℝ} (hy : y ∈ rsField) (n : ℤ) :
    y * Real.goldenRatio ^ n ∈ rsField :=
  mul_mem hy (rsField_phi_zpow n)

theorem rsField_extend_stays_countable {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure (rsConstants ∪ s) : Set ℝ).Countable :=
  subfield_closure_countable_of_countable (rsConstants_countable.union hs)

theorem rs_scaffold_below_continuum :
    (∀ n : ℤ, Real.goldenRatio ^ n ∈ rsField)
      ∧ (8 : ℝ) ∈ rsField
      ∧ (3 : ℝ) ∈ rsField
      ∧ (rsField : Set ℝ).Countable
      ∧ (rsField : Set ℝ) ≠ Set.univ :=
  ⟨rsField_phi_zpow, rsField_eight_tick, rsField_dimension,
    rsField_countable, rsField_proper⟩

end MinimalField
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
