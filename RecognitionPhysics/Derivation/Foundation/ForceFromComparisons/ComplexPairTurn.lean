import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.PairRest

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

theorem complex_parts_commute (u m : ℍ[ℝ]) (hu2 : u.imJ = 0) (hu3 : u.imK = 0) (hm2 : m.imJ = 0) (hm3 : m.imK = 0) :
    u * m = m * u := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hu2, hu3, hm2, hm3] <;>
    ring

theorem complex_pair_turn_keeps_complex_links (u : ℍ[ℝ]) (hu2 : u.imJ = 0) (hu3 : u.imK = 0)
    (ψ : Matrix (Fin 1) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hM : ∀ k j, (M k j).imJ = 0 ∧ (M k j).imK = 0) :
    (ψ.map (· * u)) * M = (ψ * M).map (· * u) :=
  pair_turn_keeps_links_if_entries_commute u ψ M
    (fun k j => complex_parts_commute u (M k j) hu2 hu3 (hM k j).1 (hM k j).2)

theorem a_nonreal_pair_turn :
    let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩]
    (∀ k j, (M k j).imJ = 0 ∧ (M k j).imK = 0) ∧ (M 0 0).imI ≠ 0 := by
  intro M
  refine ⟨?_, ?_⟩
  · intro k j
    fin_cases k <;> fin_cases j <;> simp [M, Matrix.diagonal]
  · simp [M, Matrix.diagonal]

theorem real_pair_turn_keeps_all_links (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hM : ∀ k j, (M k j).imI = 0 ∧ (M k j).imJ = 0 ∧ (M k j).imK = 0) (u : ℍ[ℝ]) (ψ : Matrix (Fin 1) (Fin 2) ℍ[ℝ]) :
    (ψ.map (· * u)) * M = (ψ * M).map (· * u) :=
  pair_turn_keeps_links_if_entries_commute u ψ M (fun k j => by
    obtain ⟨h1, h2, h3⟩ := hM k j
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2, h3] <;>
      ring)

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
