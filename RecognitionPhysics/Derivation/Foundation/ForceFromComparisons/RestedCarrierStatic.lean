import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.TurnPotentialSign

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem rested_carrier_reaches_balance {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (hg : ∀ i, 0 < g i) :
    ReachesBalance A g := by
  intro S hS _
  obtain ⟨i, hi⟩ := hS
  exact ⟨i, hi, hg i⟩

theorem rested_like_charges_never_pull_together {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 < g i) (a b : Fin n) (q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hsrc : ∀ i, groundedOut A g φ i = if i = a then q₁ else 0) :
    0 ≤ φ b ∧ 0 ≤ 2 * (q₂ * φ b) :=
  like_charges_never_pull_together A g φ hA (fun i => (hg i).le) (rested_carrier_reaches_balance A g hg) a b q₁ q₂ hq₁ hq₂
    hsrc

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
