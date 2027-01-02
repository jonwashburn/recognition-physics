import RecognitionPhysics.Derivation.Foundation.MissingCut

/-!
# Separation of nearby readings

For a complete set of comparisons one orientation of each pair suffices.
When the two ledgers have the same total log flow, the discrepancy
has opposite signs at its two extremes. Both bonds then contribute
to the difference of the two readings in the same direction.
-/

namespace RecognitionPhysics.Derivation.Foundation.ConservingReadings

open RecognitionPhysics.Ethics
open Cost BondConservation BondLedger Harm

noncomputable section

theorem centered (t x : ℝ) :
    jump t x = 2 * Real.sinh (t / 2) * Real.sinh (x + t / 2) := by
  have h (a b : ℝ) : Real.cosh (a + b) - Real.cosh (a - b) =
      2 * Real.sinh b * Real.sinh a := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  simpa only [show x + t / 2 + t / 2 = x + t by ring, add_sub_cancel_right]
    using h (x + t / 2) (t / 2)

theorem increment (t u v : ℝ) :
    jump t u - jump t v =
      4 * Real.sinh (t / 2) * Real.sinh ((u - v) / 2) *
        Real.cosh ((u + v + t) / 2) := by
  rw [centered, centered,
    show u + t / 2 = (u + v + t) / 2 + (u - v) / 2 by ring,
    show v + t / 2 = (u + v + t) / 2 - (u - v) / 2 by ring,
    Real.sinh_add, Real.sinh_sub]
  ring

theorem increment_le {u v t : ℝ} (ht : 0 < t) (huv : v ≤ u) :
    4 * Real.sinh (t / 2) * Real.sinh ((u - v) / 2) ≤ jump t u - jump t v := by
  rw [increment]
  apply le_mul_of_one_le_right _ (Real.one_le_cosh _)
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by linarith)))
    (Real.sinh_nonneg_iff.mpr (by linarith))

theorem midpoint {x y : ℝ} (h : 0 ≤ x + y) :
    2 * Real.sinh ((x + y) / 2) ≤ Real.sinh x + Real.sinh y := by
  have eq : Real.sinh x + Real.sinh y =
      2 * Real.sinh ((x + y) / 2) * Real.cosh ((x - y) / 2) := by
    conv => lhs; rw [show x = (x + y) / 2 + (x - y) / 2 by ring]
    conv => lhs; rhs; rw [show y = (x + y) / 2 - (x - y) / 2 by ring]
    rw [Real.sinh_add, Real.sinh_sub]
    ring
  rw [eq]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num)
    (Real.sinh_nonneg_iff.mpr (by linarith))) (Real.one_le_cosh _)

def discrepancy (L M : BondLedger) (i : BondId) : ℝ := L.logFlow i - M.logFlow i

def separation (t w : ℝ) : ℝ := 8 * Real.sinh (t / 2) * Real.sinh (w / 4)

theorem straddling (actor : AgentId) {t : ℝ} (ht : 0 < t)
    {L M : BondLedger} (hs : L.bonds = M.bonds) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (h : a ≠ b)
    (pa : 0 ≤ discrepancy L M a) (nb : discrepancy L M b ≤ 0) :
    separation t (discrepancy L M a - discrepancy L M b) ≤
      reading actor t L a b - reading actor t M a b := by
  rw [reading_eq actor t ha hb h, reading_eq actor t (hs ▸ ha) (hs ▸ hb) h]
  unfold separation
  unfold discrepancy at *
  have hu := increment_le ht (sub_nonneg.mp pa)
  have hv := increment_le ht (neg_le_neg (sub_nonpos.mp nb))
  have hw := midpoint (x := (L.logFlow a - M.logFlow a) / 2)
    (y := (-L.logFlow b - -M.logFlow b) / 2) (by linarith)
  rw [show ((L.logFlow a - M.logFlow a) / 2 + (-L.logFlow b - -M.logFlow b) / 2) / 2 =
    (L.logFlow a - M.logFlow a - (L.logFlow b - M.logFlow b)) / 4 by ring] at hw
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hw (Real.sinh_nonneg_iff.mpr
    (show 0 ≤ t / 2 by linarith))]

end
end RecognitionPhysics.Derivation.Foundation.ConservingReadings
