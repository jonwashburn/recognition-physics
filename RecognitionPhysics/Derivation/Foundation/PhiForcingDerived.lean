import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Constants

/-!
# Adding consecutive levels

A geometric scale with positive ratio satisfies the golden equation
when the sum of consecutive levels is the next level. The additive
composition law and the level closure enter separately.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PhiForcingDerived

open Real Constants

structure GeometricScaleSequence where
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_ne_one : ratio ≠ 1

noncomputable def GeometricScaleSequence.scale (S : GeometricScaleSequence) (n : ℕ) : ℝ :=
  S.ratio ^ n

lemma GeometricScaleSequence.scale_pos (S : GeometricScaleSequence) (n : ℕ) :
    0 < S.scale n := by
  unfold GeometricScaleSequence.scale
  exact pow_pos S.ratio_pos n

def ledgerCompose (a b : ℝ) : ℝ := a + b

lemma ledgerCompose_comm (a b : ℝ) : ledgerCompose a b = ledgerCompose b a := by
  unfold ledgerCompose; ring

lemma ledgerCompose_assoc (a b c : ℝ) :
    ledgerCompose (ledgerCompose a b) c = ledgerCompose a (ledgerCompose b c) := by
  unfold ledgerCompose; ring

def GeometricScaleSequence.isClosed (S : GeometricScaleSequence) : Prop :=
  ledgerCompose (S.scale 0) (S.scale 1) = S.scale 2

theorem closure_forces_golden_equation (S : GeometricScaleSequence)
    (h_closed : S.isClosed) : S.ratio ^ 2 = S.ratio + 1 := by

  unfold GeometricScaleSequence.isClosed at h_closed
  unfold ledgerCompose at h_closed
  unfold GeometricScaleSequence.scale at h_closed

  simp only [pow_zero, pow_one] at h_closed

  linarith

theorem closed_ratio_is_phi (S : GeometricScaleSequence)
    (h_closed : S.isClosed) : S.ratio = phi := by
  have h_eq := closure_forces_golden_equation S h_closed
  have h_pos := S.ratio_pos

  have h_phi_eq : phi ^ 2 = phi + 1 := phi_sq_eq

  have h_factor : (S.ratio - phi) * (S.ratio + phi - 1) = 0 := by
    have := h_eq
    have := h_phi_eq
    ring_nf
    nlinarith [sq_nonneg S.ratio, sq_nonneg phi]

  rcases mul_eq_zero.mp h_factor with h_diff | h_sum
  · linarith
  ·
    have : S.ratio = 1 - phi := by linarith
    have : S.ratio < 0 := by
      have hphi : phi > 1 := one_lt_phi
      linarith
    linarith

noncomputable def J (x : ℝ) : ℝ := Cost.Jcost x

theorem J_composition_decomposition (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    J (a * b) + J (a / b) = 2 * J a * J b + 2 * J a + 2 * J b := by
  unfold J Cost.Jcost
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  field_simp [ha0, hb0]
  ring

theorem J_additive_for_independent (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h_independent : J a * J b = 0) :
    J (a * b) + J (a / b) = 2 * (J a + J b) := by
  have hcomp := J_composition_decomposition a b ha hb
  nlinarith [hcomp, h_independent]

theorem J_cost_motivates_additive_composition :
    ∀ a b : ℝ, 0 < a → 0 < b → J a * J b = 0 →
      J (a * b) + J (a / b) = 2 * (J a + J b) := by
  intro a b ha hb h_independent
  exact J_additive_for_independent a b ha hb h_independent

theorem phi_forcing_complete :
    ∀ r : ℝ, r > 0 → r ≠ 1 →
      (1 + r = r^2) →
      r = phi := by
  intro r hr _hne h_closure

  have h_eq : r^2 = r + 1 := by linarith
  have h_phi_eq : phi ^ 2 = phi + 1 := phi_sq_eq

  have h_factor : (r - phi) * (r + phi - 1) = 0 := by
    ring_nf
    nlinarith [sq_nonneg r, sq_nonneg phi]
  rcases mul_eq_zero.mp h_factor with h_diff | h_sum
  · linarith
  · have : r = 1 - phi := by linarith
    have : r < 0 := by linarith [one_lt_phi]
    linarith

def LedgerComplete (S : GeometricScaleSequence) : Prop :=
  ∀ n m : ℕ, ∃ k : ℕ, S.scale n + S.scale m = S.scale k

theorem minimal_closure_sufficient :
    ∀ S : GeometricScaleSequence,
      S.isClosed ↔ S.scale 0 + S.scale 1 = S.scale 2 := by
  intro S
  unfold GeometricScaleSequence.isClosed ledgerCompose
  rfl

end PhiForcingDerived
end Foundation
end RecognitionPhysics.Derivation
