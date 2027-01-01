import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace SimplicialLedger
namespace LorentzEmergence

open Constants Real

noncomputable section

def axis_dispersion (a k : ℝ) : ℝ :=
  (2 / a ^ 2) * (1 - Real.cos (a * k))

def dispersion (a : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, axis_dispersion a (k i)

def continuum_isotropic (k : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (k i) ^ 2

theorem axis_dispersion_upper_bound (a k : ℝ) (ha : 0 < a) :
    axis_dispersion a k ≤ k ^ 2 := by
  unfold axis_dispersion
  have h_cos : 1 - (a * k) ^ 2 / 2 ≤ Real.cos (a * k) :=
    Real.one_sub_sq_div_two_le_cos
  have ha2_pos : 0 < a ^ 2 := pow_pos ha 2
  have ha2_ne : a ^ 2 ≠ 0 := ne_of_gt ha2_pos
  have h1 : 1 - Real.cos (a * k) ≤ (a * k) ^ 2 / 2 := by linarith
  calc (2 / a ^ 2) * (1 - Real.cos (a * k))
      ≤ (2 / a ^ 2) * ((a * k) ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left h1
        apply div_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt ha2_pos)
    _ = k ^ 2 := by field_simp

theorem axis_dispersion_nonneg (a k : ℝ) (_ha : 0 < a) :
    0 ≤ axis_dispersion a k := by
  unfold axis_dispersion
  apply mul_nonneg
  · apply div_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg a)
  · linarith [Real.cos_le_one (a * k)]

theorem dispersion_upper_bound_by_isotropic
    (a : ℝ) (ha : 0 < a) (k : Fin 3 → ℝ) :
    dispersion a k ≤ continuum_isotropic k := by
  unfold dispersion continuum_isotropic
  apply Finset.sum_le_sum
  intro i _
  exact axis_dispersion_upper_bound a (k i) ha

theorem dispersion_nonneg (a : ℝ) (ha : 0 < a) (k : Fin 3 → ℝ) :
    0 ≤ dispersion a k := by
  unfold dispersion
  apply Finset.sum_nonneg
  intro i _
  exact axis_dispersion_nonneg a (k i) ha

theorem isotropic_envelope_rotation_invariant
    (a : ℝ) (ha : 0 < a) (k k' : Fin 3 → ℝ)
    (h_same_mag : continuum_isotropic k = continuum_isotropic k') :
    dispersion a k ≤ continuum_isotropic k' := by
  rw [← h_same_mag]
  exact dispersion_upper_bound_by_isotropic a ha k

theorem axis_dispersion_sandwich (a k : ℝ) (ha : 0 < a) :
    0 ≤ k ^ 2 - axis_dispersion a k ∧ k ^ 2 - axis_dispersion a k ≤ k ^ 2 := by
  refine ⟨?_, ?_⟩
  · linarith [axis_dispersion_upper_bound a k ha]
  · linarith [axis_dispersion_nonneg a k ha]

structure LorentzEmergenceCert where
  upper_bound : ∀ (a : ℝ) (_ : 0 < a) (k : Fin 3 → ℝ),
    dispersion a k ≤ continuum_isotropic k
  nonneg : ∀ (a : ℝ) (_ : 0 < a) (k : Fin 3 → ℝ),
    0 ≤ dispersion a k
  envelope_isotropic : ∀ (a : ℝ) (_ : 0 < a) (k k' : Fin 3 → ℝ),
    continuum_isotropic k = continuum_isotropic k' →
    dispersion a k ≤ continuum_isotropic k'
  sandwich : ∀ (a : ℝ) (_ : 0 < a) (k : ℝ),
    0 ≤ k ^ 2 - axis_dispersion a k ∧ k ^ 2 - axis_dispersion a k ≤ k ^ 2

def lorentzEmergenceCert : LorentzEmergenceCert where
  upper_bound := fun a ha k => dispersion_upper_bound_by_isotropic a ha k
  nonneg := fun a ha k => dispersion_nonneg a ha k
  envelope_isotropic := fun a ha k k' h => isotropic_envelope_rotation_invariant a ha k k' h
  sandwich := fun a ha k => axis_dispersion_sandwich a k ha

end

end LorentzEmergence
end SimplicialLedger
end Foundation
end RecognitionPhysics.Derivation
