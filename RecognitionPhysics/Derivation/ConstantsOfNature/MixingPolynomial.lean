import RecognitionPhysics.Derivation.ConstantsOfNature.MixingFeasibility

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

/-- The squared radius after clearing the common denominators. -/
def product (r : Reading) : ℝ :=
  r.e3 * r.e2 * (1 - r.e3 - r.e2) * r.mu3 * (1 - r.e3 - r.mu3)

def offset (r : Reading) : ℝ :=
  r.e2 * (1 - r.e3 - r.mu3) + (1 - r.e3 - r.e2) * r.mu3 * r.e3

def horizontal (r : Reading) : ℝ := (1 - r.e3)^2 * r.mu1 - offset r

def vertical (r : Reading) : ℝ := 2 * (1 - r.e3) * r.j

def Equation (r : Reading) : Prop := horizontal r ^ 2 + vertical r ^ 2 = 4 * product r

def Feasible (r : Reading) : Prop := (Bounds r ∧ Equation r) ∨ Edge r

def Identifying (r : Reading) : Prop := Bounds r ∧ Equation r ∧ 0 < product r

theorem offset_eq {r : Reading} (b : Bounds r) :
    offset r = (1 - r.e3)^2 * center (xOf r) (yOf r) (zOf r) := by
  obtain ⟨a,c,x,z⟩ := angles_squared b
  rw [offset, ← x, ← z, ← c, ← a, center, mul_pow, mul_pow, mul_pow,
    cos_square (xOf r), cos_square (zOf r)]
  ring

theorem product_eq {r : Reading} (b : Bounds r) :
    product r = (1 - r.e3)^2 * size r ^ 2 := by
  obtain ⟨a,c,x,z⟩ := angles_squared b
  rw [product, ← x, ← z, ← c, ← a, size, strength, arm]
  simp only [mul_pow, cos_square (xOf r), cos_square (zOf r)]
  ring

theorem norm_scaled {r : Reading} (b : Bounds r) :
    horizontal r ^ 2 + vertical r ^ 2 = 4 * (1 - r.e3)^2 * ‖residual r‖ ^ 2 := by
  rw [horizontal, vertical, offset_eq b, Complex.sq_norm, Complex.normSq_apply]
  simp only [residual]
  ring

theorem circle_iff {r : Reading} (b : Bounds r) : Circle r ↔ Equation r := by
  rw [Equation, norm_scaled b, product_eq b, ← mul_assoc]
  have h : 0 < 1 - r.e3 := sub_pos.mpr b.2.1
  have n : 4 * (1 - r.e3)^2 ≠ 0 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (size_nonneg r)).symm.trans ?_
  exact ⟨fun e => congrArg (fun a => 4 * (1 - r.e3)^2 * a) e,mul_left_cancel₀ n⟩

theorem product_pos {r : Reading} (b : Bounds r) : 0 < product r ↔ 0 < size r := by
  rw [product_eq b]
  have h : 0 < 1 - r.e3 := sub_pos.mpr b.2.1
  have n : 0 < (1 - r.e3)^2 := by positivity
  rw [mul_pos_iff_of_pos_left n, sq_pos_iff, ne_comm, lt_iff_le_and_ne,
    and_iff_right (size_nonneg r)]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
