import Mathlib
import RecognitionPhysics.Derivation.Foundation.LedgerCanonicality

/-!
# Regularity data

The continuity, convexity and curvature requirements are assumptions.
The structures package them together or present them individually.
Reconstruction still requires the hypotheses of the theorem.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace ClosedFramework

open LedgerCanonicality

structure ClosedObservableFramework where
  S : Type
  T : S → S
  r : S → ℝ
  r_pos : ∀ s, 0 < r s
  nontrivial : ∃ s₁ s₂ : S, r s₁ ≠ r s₂
  S_countable : ∃ (f : ℕ → S), Function.Surjective f
  no_continuous_moduli : ∀ (embed : ℝ → S), ¬ Function.Injective embed
  charge : S → ℝ
  charge_conserved : ∀ s, charge (T s) = charge s

theorem comparison_irrefl (F : ClosedObservableFramework) (s : F.S) :
    ¬ (F.r s ≠ F.r s) := by simp

theorem comparison_symm (F : ClosedObservableFramework) (s₁ s₂ : F.S) :
    F.r s₁ ≠ F.r s₂ → F.r s₂ ≠ F.r s₁ := Ne.symm

structure RegularityCert (J : ℝ → ℝ) : Prop where
  continuous : ContinuousOn J (Set.Ioi 0)
  strict_convex : StrictConvexOn ℝ (Set.Ioi 0) J
  calibration : (deriv (deriv (fun t => J (Real.exp t)))) 0 = 1

structure ContinuityFromFiniteDescription (J : ℝ → ℝ) : Prop where
  continuous : ContinuousOn J (Set.Ioi 0)

structure StrictConvexityFromClosure (J : ℝ → ℝ) : Prop where
  strict_convex : StrictConvexOn ℝ (Set.Ioi 0) J

structure CalibrationFromUnitChoice (J : ℝ → ℝ) : Prop where
  calibration : (deriv (deriv (fun t => J (Real.exp t)))) 0 = 1

structure FiniteDescriptionRegularity (J : ℝ → ℝ) : Prop where
  continuity : ContinuityFromFiniteDescription J
  convexity : StrictConvexityFromClosure J
  calibration : CalibrationFromUnitChoice J

def FiniteDescriptionRegularity.toRegularityCert {J : ℝ → ℝ}
    (h : FiniteDescriptionRegularity J) : RegularityCert J where
  continuous := h.continuity.continuous
  strict_convex := h.convexity.strict_convex
  calibration := h.calibration.calibration

def RegularityCert.toFiniteDescriptionRegularity {J : ℝ → ℝ}
    (h : RegularityCert J) : FiniteDescriptionRegularity J where
  continuity := ⟨h.continuous⟩
  convexity := ⟨h.strict_convex⟩
  calibration := ⟨h.calibration⟩

noncomputable def ledger_reconstruction
    (F : ClosedObservableFramework)
    (J : ℝ → ℝ)
    (hJ_sym : ∀ x : ℝ, 0 < x → J x = J x⁻¹)
    (hJ_unit : J 1 = 0)
    (hJ_reg : FiniteDescriptionRegularity J)
    (hJ_suff : ∀ (x₁ x₂ y : ℝ), 0 < x₁ → 0 < x₂ →
      J x₁ = J x₂ → 0 < y →
      J (x₁ * y) + J (x₁ / y) = J (x₂ * y) + J (x₂ / y)) :
    ZeroParameterComparisonLedger :=
  let hJ_legacy := hJ_reg.toRegularityCert
  let ⟨hJ_cont, hJ_conv, hJ_cal⟩ := hJ_legacy
  { Carrier := F.S
    carrier_nonempty := by obtain ⟨s₁, _, _⟩ := F.nontrivial; exact ⟨s₁⟩
    carrier_countable := F.S_countable
    cost :=
      { J := J
        reciprocal_sym := hJ_sym
        unit_norm := hJ_unit
        strict_convex := hJ_conv
        continuous := hJ_cont
        calibration := hJ_cal }
    charge :=
      { charge := F.charge }
    no_free_knobs := F.no_continuous_moduli
    cost_sufficient := hJ_suff
    has_composition := fun x y hx hy =>
      ⟨fun a _ => J (x * y) + J (x / y), rfl⟩
    composition_continuous := fun x y hx hy =>
      ⟨fun a _ => J (x * y) + J (x / y), continuous_const, rfl⟩ }

end ClosedFramework
end Foundation
end RecognitionPhysics.Derivation
