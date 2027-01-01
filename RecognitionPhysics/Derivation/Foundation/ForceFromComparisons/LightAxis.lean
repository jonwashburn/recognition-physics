import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

theorem commutes_iff_axes_parallel (g H : ℍ[ℝ]) :
    g * H = H * g ↔
      (g.imJ * H.imK - g.imK * H.imJ = 0 ∧ g.imK * H.imI - g.imI * H.imK = 0 ∧ g.imI * H.imJ - g.imJ * H.imI = 0) := by
  constructor
  · intro h
    have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 / 2
    · linear_combination h2 / 2
    · linear_combination h3 / 2
  · rintro ⟨h1, h2, h3⟩
    ext
    · simp only [Quaternion.re_mul]; ring
    · simp only [Quaternion.imI_mul]; linear_combination 2 * h1
    · simp only [Quaternion.imJ_mul]; linear_combination 2 * h2
    · simp only [Quaternion.imK_mul]; linear_combination 2 * h3

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
