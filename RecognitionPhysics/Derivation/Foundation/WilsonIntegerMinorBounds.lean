import RecognitionPhysics.Derivation.Foundation.WilsonWeightedVolumeProjection
import Mathlib.Analysis.InnerProductSpace.Orientation

namespace RecognitionPhysics.Derivation.Foundation.WilsonIntegerMinorBounds
open Matrix Finset Module
open scoped BigOperators
noncomputable section
variable {r : ℕ}

theorem abs_det_le_column_norms (A : Matrix (Fin r) (Fin r) ℝ) :
    |A.det| ≤ ∏ j : Fin r, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin r))‖ := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun j => WithLp.toLp 2 (fun i => A i j)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r) := ⟨by simp⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
  have he : b.toBasis.toMatrix v = A := by
    ext i j
    rfl
  rw [Basis.det_apply,he] at h
  exact h

theorem abs_det_le_of_column_squares (A : Matrix (Fin r) (Fin r) ℝ)
    (ν : ℝ) (hν : 0 ≤ ν) (hA : ∀ j, (∑ i, (A i j)^2) ≤ ν^2) :
    |A.det| ≤ ν^r := by
  have hc (j : Fin r) :
      ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin r))‖ ≤ ν := by
    have hn := EuclideanSpace.norm_sq_eq
      (WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin r))
    simp only [PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] at hn
    have hh := hA j
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => A i j) : EuclideanSpace ℝ (Fin r))]
  calc
    _ ≤ _ := abs_det_le_column_norms A
    _ ≤ ∏ _j : Fin r, ν := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hc j)
    _ = _ := by simp

theorem integer_det_abs_ge_one (A : Matrix (Fin r) (Fin r) ℤ) (hA : A.det ≠ 0) :
    (1 : ℝ) ≤ |(A.det : ℝ)| := by
  have h : (1 : ℤ) ≤ |A.det| := by
    have hp : (0 : ℤ) < |A.det| := abs_pos.mpr hA
    omega
  exact_mod_cast h

theorem integer_inverse_coordinate_bound (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℝ) (hA : A.det ≠ 0) (ν : ℝ) (hν : 0 ≤ ν)
    (hcol : ∀ i j, (∑ k, (((A.map (Int.castRingHom ℝ)).updateCol j b) k i)^2) ≤ ν^2)
    (j : Fin r) :
    |((A.map (Int.castRingHom ℝ))⁻¹ *ᵥ b) j| ≤ ν^r := by
  let M : Matrix (Fin r) (Fin r) ℝ := A.map (Int.castRingHom ℝ)
  have hd : M.det = (A.det : ℝ) := (Int.castRingHom ℝ).map_det A |>.symm
  have hd0 : M.det ≠ 0 := by rw [hd]; exact_mod_cast hA
  have hden : 1 ≤ |M.det| := by rw [hd]; exact integer_det_abs_ge_one A hA
  have he := WilsonWeightedVolumeProjection.det_mul_inverse_coordinate M b hd0 j
  have he' := congrArg abs he
  rw [abs_mul] at he'
  have hu := abs_det_le_of_column_squares (M.updateCol j b) ν hν (fun i => hcol i j)
  calc
    _ ≤ |M.det| * |(M⁻¹ *ᵥ b) j| := by nlinarith [abs_nonneg ((M⁻¹ *ᵥ b) j)]
    _ = |(M.updateCol j b).det| := he'
    _ ≤ _ := hu

end
end RecognitionPhysics.Derivation.Foundation.WilsonIntegerMinorBounds
