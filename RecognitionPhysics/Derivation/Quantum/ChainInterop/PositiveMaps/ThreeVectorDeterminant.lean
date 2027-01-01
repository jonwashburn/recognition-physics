import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.MixedPolynomialZero
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix

def threeVectorDet (a b c : Fin 3 → ℂ) : ℂ := Matrix.det ![a, b, c]

theorem mixed_cubic_nonzero_leading_has_zero (l a b c d e : ℂ) (hl : l ≠ 0) :
    ∃ z : ℂ, l * z ^ 2 * star z + a * z ^ 2 + b * z * star z +
      c * z + d * star z + e = 0 := by
  obtain ⟨z, hz⟩ := mixed_cubic_has_zero (a / l) (b / l) (c / l) (d / l) (e / l)
  refine ⟨z, ?_⟩
  have he : l * z ^ 2 * star z + a * z ^ 2 + b * z * star z + c * z + d * star z + e =
      l * (z ^ 2 * star z + a / l * z ^ 2 + b / l * z * star z +
        c / l * z + d / l * star z + e / l) := by field_simp [hl]
  rw [he, hz, mul_zero]

theorem threeVectorDet_shift (A B C e f g : Fin 3 → ℂ) (t : ℂ) :
    threeVectorDet (A - t • e) (B - t • f) (C - star t • g) =
      -threeVectorDet e f g * t ^ 2 * star t +
      threeVectorDet e f C * t ^ 2 +
      (threeVectorDet e B g + threeVectorDet A f g) * t * star t -
      (threeVectorDet e B C + threeVectorDet A f C) * t -
      threeVectorDet A B g * star t + threeVectorDet A B C := by
  simp [threeVectorDet, Matrix.det_fin_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem threeVectorDet_shift_has_zero (A B C e f g : Fin 3 → ℂ)
    (hb : threeVectorDet e f g ≠ 0) :
    ∃ t : ℂ, threeVectorDet (A - t • e) (B - t • f) (C - star t • g) = 0 := by
  obtain ⟨t, ht⟩ := mixed_cubic_nonzero_leading_has_zero
    (-threeVectorDet e f g) (threeVectorDet e f C)
    (threeVectorDet e B g + threeVectorDet A f g)
    (-(threeVectorDet e B C + threeVectorDet A f C))
    (-threeVectorDet A B g) (threeVectorDet A B C) (neg_ne_zero.mpr hb)
  refine ⟨t, ?_⟩
  rw [threeVectorDet_shift]
  convert ht using 1; ring

theorem threeVectorDet_zero_common_orthogonal (a b c : Fin 3 → ℂ)
    (hd : threeVectorDet a b c = 0) :
    ∃ z : Fin 3 → ℂ, z ≠ 0 ∧
      star a ⬝ᵥ z = 0 ∧ star b ⬝ᵥ z = 0 ∧ star c ⬝ᵥ z = 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hrows : a ⬝ᵥ v = 0 ∧ b ⬝ᵥ v = 0 ∧ c ⬝ᵥ v = 0 := by
    exact ⟨by simpa [Matrix.mulVec] using congr_fun he 0,
      by simpa [Matrix.mulVec] using congr_fun he 1,
      by simpa [Matrix.mulVec] using congr_fun he 2⟩
  refine ⟨star v, ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hv
    simpa using congrArg star hz
  · rw [star_dotProduct_star, dotProduct_comm, hrows.1, star_zero]
  · rw [star_dotProduct_star, dotProduct_comm, hrows.2.1, star_zero]
  · rw [star_dotProduct_star, dotProduct_comm, hrows.2.2, star_zero]

theorem shifted_three_vectors_common_orthogonal (A B C e f g : Fin 3 → ℂ)
    (hb : threeVectorDet e f g ≠ 0) :
    ∃ t : ℂ, ∃ z : Fin 3 → ℂ, z ≠ 0 ∧
      star (A - t • e) ⬝ᵥ z = 0 ∧ star (B - t • f) ⬝ᵥ z = 0 ∧
      star (C - star t • g) ⬝ᵥ z = 0 := by
  obtain ⟨t, ht⟩ := threeVectorDet_shift_has_zero A B C e f g hb
  exact ⟨t, threeVectorDet_zero_common_orthogonal _ _ _ ht⟩

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
