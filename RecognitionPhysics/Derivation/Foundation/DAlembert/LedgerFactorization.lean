import Mathlib
import RecognitionPhysics.Derivation.Foundation.LedgerCanonicality
import RecognitionPhysics.Derivation.Foundation.DAlembert.FactorizationForcing

/-!
# Conditions on a combiner

In the lifting argument, the values of J at positive inputs must
cover all real numbers. A nonnegative cost cannot have this property.
The value of the combiner at (1, 1) is a separate premise. These
conditional results do not supply those requirements for Jcost.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace LedgerFactorization

open LedgerCanonicality
open FactorizationForcing

structure ContextualSubstitutivity (J : ℝ → ℝ) where
  combiner : ℝ → ℝ → ℝ
  factors : ∀ x y : ℝ, 0 < x → 0 < y →
    J (x * y) + J (x / y) = combiner (J x) (J y)

structure RegroupingInvariance (J : ℝ → ℝ) extends ContextualSubstitutivity J where
  symmetric : ∀ u v, combiner u v = combiner v u
  zero_boundary : ∀ u, combiner u 0 = 2 * u
  unit_diagonal : combiner 1 1 = 6
  right_affine : ∀ u, ∃ α β, ∀ v, combiner u v = α * v + β

def substitutivity_forces_factorization
    (J : ℝ → ℝ) (hJ0 : J 1 = 0)
    (hSym : ∀ x : ℝ, 0 < x → J x = J x⁻¹)
    (P : ℝ → ℝ → ℝ)
    (hComp : ∀ x y : ℝ, 0 < x → 0 < y →
      J (x * y) + J (x / y) = P (J x) (J y)) :
    ContextualSubstitutivity J :=
  ⟨P, hComp⟩

theorem combiner_symmetric
    (J : ℝ → ℝ)
    (hSym : ∀ x : ℝ, 0 < x → J x = J x⁻¹)
    (P : ℝ → ℝ → ℝ)
    (hComp : ∀ x y : ℝ, 0 < x → 0 < y →
      J (x * y) + J (x / y) = P (J x) (J y))
    (hSurj : ∀ a : ℝ, ∃ x : ℝ, 0 < x ∧ J x = a) :
    ∀ u v, P u v = P v u := by
  intro u v
  obtain ⟨x, hx, hJx⟩ := hSurj u
  obtain ⟨y, hy, hJy⟩ := hSurj v
  have h1 := hComp x y hx hy
  have h2 := hComp y x hy hx
  rw [hJx, hJy] at h1
  rw [hJy, hJx] at h2
  have hxy : x * y = y * x := mul_comm x y
  have hrecip : J (x / y) = J (y / x) := by
    rw [hSym (x / y) (div_pos hx hy)]
    congr 1
    field_simp
  rw [hxy, hrecip] at h1
  linarith

theorem combiner_zero_boundary
    (J : ℝ → ℝ) (hJ0 : J 1 = 0)
    (P : ℝ → ℝ → ℝ)
    (hComp : ∀ x y : ℝ, 0 < x → 0 < y →
      J (x * y) + J (x / y) = P (J x) (J y))
    (hSurj : ∀ a : ℝ, ∃ x : ℝ, 0 < x ∧ J x = a) :
    ∀ u, P u 0 = 2 * u := by
  intro u
  obtain ⟨x, hx, hJx⟩ := hSurj u
  have h := hComp x 1 hx one_pos
  rw [mul_one, div_one, hJ0] at h
  rw [← hJx]
  linarith

def ledger_forces_regrouping
    (J : ℝ → ℝ) (hJ0 : J 1 = 0)
    (hSym : ∀ x : ℝ, 0 < x → J x = J x⁻¹)
    (P : ℝ → ℝ → ℝ)
    (hComp : ∀ x y : ℝ, 0 < x → 0 < y →
      J (x * y) + J (x / y) = P (J x) (J y))
    (hSurj : ∀ a : ℝ, ∃ x : ℝ, 0 < x ∧ J x = a)
    (hAffine : ∀ u, ∃ α β, ∀ v, P u v = α * v + β)
    (hP11 : P 1 1 = 6) :
    RegroupingInvariance J :=
  { combiner := P
    factors := hComp
    symmetric := combiner_symmetric J hSym P hComp hSurj
    zero_boundary := combiner_zero_boundary J hJ0 P hComp hSurj
    unit_diagonal := hP11
    right_affine := hAffine }

theorem regrouping_forces_gate
    (J : ℝ → ℝ) (R : RegroupingInvariance J) :
    FactorizationAssociativityGate R.combiner :=
  { symmetric := R.symmetric
    rightAffine := R.right_affine
    zeroBoundary := R.zero_boundary
    unitDiagonal := R.unit_diagonal }

theorem ledger_forces_rcl
    (J : ℝ → ℝ) (R : RegroupingInvariance J) :
    ∀ u v, R.combiner u v = 2 * u * v + 2 * u + 2 * v :=
  gate_forces_rcl R.combiner (regrouping_forces_gate J R)

end LedgerFactorization
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
