import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

variable {G : Type*} [CommGroup G]

def DAlembert (H : G → ℝ) : Prop :=
  ∀ x y : G, H (x * y) + H (x / y) = 2 * H x * H y

def RCL (C : G → ℝ) : Prop :=
  ∀ x y : G,
    C (x * y) + C (x / y) = 2 * C x + 2 * C y + 2 * C x * C y

def NonnegativeNormalization (C : G → ℝ) : Prop :=
  ∀ x : G, 0 ≤ C x

def Reciprocal (C : G → ℝ) : Prop :=
  ∀ x : G, C x⁻¹ = C x

def affineH (C : G → ℝ) : G → ℝ :=
  fun x => C x + 1

def affineC (H : G → ℝ) : G → ℝ :=
  fun x => H x - 1

omit [CommGroup G] in
@[simp] theorem affineH_apply (C : G → ℝ) (x : G) : affineH C x = C x + 1 := rfl

omit [CommGroup G] in
@[simp] theorem affineC_apply (H : G → ℝ) (x : G) : affineC H x = H x - 1 := rfl

omit [CommGroup G] in
theorem affineC_affineH (C : G → ℝ) : affineC (affineH C) = C := by
  funext x
  simp [affineC, affineH]

omit [CommGroup G] in
theorem affineH_affineC (H : G → ℝ) : affineH (affineC H) = H := by
  funext x
  simp [affineC, affineH]

theorem RCL.identity_of_nonnegative {C : G → ℝ}
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    C 1 = 0 := by
  have h := hRCL 1 1
  have h' : C 1 + C 1 = 2 * C 1 + 2 * C 1 + 2 * C 1 * C 1 := by
    simpa using h
  have hquad : C 1 * (C 1 + 1) = 0 := by
    nlinarith
  have hcases : C 1 = 0 ∨ C 1 + 1 = 0 := mul_eq_zero.mp hquad
  rcases hcases with hzero | hneg
  · exact hzero
  · have hnonneg : 0 ≤ C 1 := hNonneg 1
    linarith

theorem RCL.reciprocal_of_identity {C : G → ℝ}
    (hRCL : RCL C) (hOne : C 1 = 0) :
    Reciprocal C := by
  intro x
  have h := hRCL 1 x
  have hx : C x + C x⁻¹ = 2 * C x := by
    simpa [hOne, one_div] using h
  linarith

theorem RCL.reciprocal_of_nonnegative {C : G → ℝ}
    (hRCL : RCL C) (hNonneg : NonnegativeNormalization C) :
    Reciprocal C :=
  hRCL.reciprocal_of_identity (hRCL.identity_of_nonnegative hNonneg)

theorem rcl_iff_dAlembert_affineH (C : G → ℝ) :
    RCL C ↔ DAlembert (affineH C) := by
  constructor
  · intro hRCL x y
    specialize hRCL x y
    simp only [affineH_apply]
    nlinarith
  · intro hDA x y
    specialize hDA x y
    simp only [affineH_apply] at hDA
    nlinarith

theorem dAlembert_iff_rcl_affineC (H : G → ℝ) :
    DAlembert H ↔ RCL (affineC H) := by
  constructor
  · intro hDA
    rw [rcl_iff_dAlembert_affineH, affineH_affineC]
    exact hDA
  · intro hRCL
    rw [rcl_iff_dAlembert_affineH, affineH_affineC] at hRCL
    exact hRCL

theorem DAlembert.identity_eq_zero_or_one {H : G → ℝ} (hDA : DAlembert H) :
    H 1 = 0 ∨ H 1 = 1 := by
  have h := hDA 1 1
  have h' : H 1 + H 1 = 2 * H 1 * H 1 := by
    simpa using h
  have hquad : H 1 * (H 1 - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hquad with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem DAlembert.reciprocal_of_identity {H : G → ℝ}
    (hDA : DAlembert H) (hOne : H 1 = 1) :
    ∀ x : G, H x⁻¹ = H x := by
  intro x
  have h := hDA 1 x
  have hx : H x + H x⁻¹ = 2 * H x := by
    simpa [hOne, one_div] using h
  linarith

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation
