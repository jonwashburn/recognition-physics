import Mathlib
import RecognitionPhysics.Derivation.Cost

/-!
# The balanced positive ratio

Here existence is defined as positivity and zero defect. With that
definition the only structured ratio is one. This identifies the zero
set of a function. The interpretation of the predicate is separate.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LawOfExistence

open Real

noncomputable def J (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

noncomputable def defect (x : ℝ) : ℝ := J x

@[simp] theorem defect_at_one : defect 1 = 0 := by simp [defect, J]

theorem defect_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ defect x := by
  simp only [defect, J]
  have hx0 : x ≠ 0 := hx.ne'
  have h : 0 ≤ (x - 1)^2 / x := by positivity
  calc (x + x⁻¹) / 2 - 1 = ((x - 1)^2 / x) / 2 := by field_simp; ring
    _ ≥ 0 := by positivity

structure Exists (x : ℝ) : Prop where
  pos : 0 < x
  defect_zero : defect x = 0

def DefectCollapse (x : ℝ) : Prop := 0 < x ∧ defect x = 0

theorem defect_zero_iff_one {x : ℝ} (hx : 0 < x) : defect x = 0 ↔ x = 1 := by
  simp only [defect, J]
  constructor
  · intro h
    have hx0 : x ≠ 0 := hx.ne'

    have h1 : x + x⁻¹ = 2 := by linarith

    have h2 : x * (x + x⁻¹) = x * 2 := by rw [h1]
    have h3 : x^2 + 1 = 2 * x := by field_simp at h2; linarith
    nlinarith [sq_nonneg (x - 1)]
  · intro h; simp [h]

theorem exists_implies_defect_zero {x : ℝ} (h : Exists x) : defect x = 0 :=
  h.defect_zero

theorem defect_zero_implies_exists {x : ℝ} (hpos : 0 < x) (hdef : defect x = 0) :
    Exists x := ⟨hpos, hdef⟩

theorem law_of_existence (x : ℝ) : Exists x ↔ DefectCollapse x :=
  ⟨fun ⟨hpos, hdef⟩ => ⟨hpos, hdef⟩, fun ⟨hpos, hdef⟩ => ⟨hpos, hdef⟩⟩

theorem exists_iff_unity {x : ℝ} (hx : 0 < x) : Exists x ↔ x = 1 :=
  ⟨fun ⟨_, hdef⟩ => (defect_zero_iff_one hx).mp hdef,
   fun h => ⟨hx, (defect_zero_iff_one hx).mpr h⟩⟩

theorem unity_unique_existent : ∀ x : ℝ, Exists x ↔ x = 1 := by
  intro x
  constructor
  · intro ⟨hpos, hdef⟩; exact (defect_zero_iff_one hpos).mp hdef
  · intro h; subst h; exact ⟨one_pos, defect_at_one⟩

theorem defect_one : defect 1 = 0 := defect_at_one

theorem defect_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : 0 < defect x := by
  have h_nn := defect_nonneg hx
  have h_ne_zero : defect x ≠ 0 := fun h => hne ((defect_zero_iff_one hx).mp h)
  exact lt_of_le_of_ne h_nn (Ne.symm h_ne_zero)

theorem defect_tendsto_atTop_at_zero :
    Filter.Tendsto defect (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  unfold defect J

  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  rw [Filter.tendsto_atTop]
  intro r
  rw [Filter.tendsto_atTop] at hinv
  have hev := hinv (2 * (r + 2))

  have hpos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < x := eventually_mem_nhdsWithin
  apply Filter.Eventually.mono (hev.and hpos)
  intro x ⟨hinvx, hx0⟩
  have h1 : (x + x⁻¹) / 2 - 1 ≥ x⁻¹ / 2 - 1 := by linarith
  have h2 : x⁻¹ / 2 - 1 ≥ (2 * (r + 2)) / 2 - 1 := by linarith
  linarith

theorem nothing_cannot_exist (C : ℝ) :
    ∃ ε > 0, ∀ x, 0 < x → x < ε → C < defect x := by

  use 1 / (2 * (|C| + 2))
  constructor
  · positivity
  · intro x hxpos hxlt

    have hbound : 0 < 2 * (|C| + 2) := by positivity
    have hinv : 2 * (|C| + 2) < x⁻¹ := by
      rw [inv_eq_one_div, lt_one_div hbound hxpos]
      exact hxlt
    simp only [defect, J]
    have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hxpos

    have h1 : x⁻¹ / 2 > |C| + 1 := by linarith
    have h2 : (x + x⁻¹) / 2 ≥ x⁻¹ / 2 := by
      have : x ≥ 0 := le_of_lt hxpos
      linarith
    have h3 : |C| ≥ C := le_abs_self C
    linarith

def StructuredSet : Set ℝ := {x : ℝ | 0 < x ∧ defect x = 0}

theorem structured_set_singleton : StructuredSet = {1} := by
  ext x
  simp only [StructuredSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨hpos, hdef⟩; exact (defect_zero_iff_one hpos).mp hdef
  · intro h; subst h; exact ⟨one_pos, defect_at_one⟩

theorem mem_structured_iff_exists {x : ℝ} : x ∈ StructuredSet ↔ Exists x :=
  ⟨fun ⟨hpos, hdef⟩ => ⟨hpos, hdef⟩, fun ⟨hpos, hdef⟩ => ⟨hpos, hdef⟩⟩

theorem existence_economically_inevitable :
    ∃! x : ℝ, 0 < x ∧ ∀ y, 0 < y → defect x ≤ defect y := by
  refine ⟨1, ⟨one_pos, ?_⟩, ?_⟩
  · intro y hy
    rw [defect_at_one]
    exact defect_nonneg hy
  · intro z ⟨hzpos, hzmin⟩
    have h1 : defect z ≤ defect 1 := hzmin 1 one_pos
    rw [defect_at_one] at h1
    have h2 : defect z = 0 := le_antisymm h1 (defect_nonneg hzpos)
    exact (defect_zero_iff_one hzpos).mp h2

theorem complete_law_of_existence {x : ℝ} (hx : 0 < x) :
    Exists x ↔ defect x = 0 ∧ x ∈ StructuredSet ∧ x = 1 := by
  constructor
  · intro hex
    refine ⟨hex.defect_zero, mem_structured_iff_exists.mpr hex, ?_⟩
    exact (exists_iff_unity hx).mp hex
  · intro ⟨_, _, h3⟩
    subst h3
    exact ⟨one_pos, defect_at_one⟩

end LawOfExistence
end Foundation
end RecognitionPhysics.Derivation
