import RecognitionPhysics.Derivation.Foundation.LedgerCanonicality
import RecognitionPhysics.Derivation.Foundation.DAlembert.WLOGAlphaOne
import RecognitionPhysics.Derivation.Cost.Convexity

/-! # What information a cost retains about a ratio

Strict convexity and reciprocal symmetry give an exact description of the
fibers on positive ratios. The substitution rule follows. In the stated
ledger structure any admissible cost can accompany the same states and charge.
-/

namespace RecognitionPhysics.Derivation.Foundation.CostRepresentatives

open LedgerCanonicality
noncomputable section

theorem interior (A : AdmissibleCost) {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (he : A.J x = A.J z) :
    A.J y < A.J x := by
  have hxz := hxy.trans hyz
  have hp := sub_pos.mpr hxz
  have ha := div_pos (sub_pos.mpr hyz) hp
  have hb := div_pos (sub_pos.mpr hxy) hp
  have hab : (z-y)/(z-x) + (y-x)/(z-x) = 1 := by field_simp; ring
  have hav : (z-y)/(z-x)*x + (y-x)/(z-x)*z = y := by field_simp; ring
  have h := A.strict_convex.2 (show x ∈ Set.Ioi 0 from hx)
    (show z ∈ Set.Ioi 0 from hx.trans hxz) hxz.ne ha hb hab
  simp only [smul_eq_mul] at h
  rwa [hav, ← he, ← add_mul, hab, one_mul] at h

theorem product_one (A : AdmissibleCost) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (he : A.J x = A.J y) :
    x*y = 1 := by
  have hy := hx.trans hxy
  rcases lt_trichotomy (x*y) 1 with h | h | h
  · have hi : y < x⁻¹ := by
      rw [← one_div, lt_div_iff₀ hx, mul_comm]
      exact h
    exact False.elim (he.not_gt (interior A hx hxy hi (A.reciprocal_sym x hx)))
  · exact h
  have hi : y⁻¹ < x := by
    rw [← one_div, div_lt_iff₀ hy]
    exact h
  have hs := A.reciprocal_sym y hy
  have H := interior A (inv_pos.mpr hy) hi hxy hs.symm
  rw [← hs] at H
  exact False.elim (he.not_lt H)

theorem fiber_iff (A : AdmissibleCost) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A.J x = A.J y ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro he
    rcases lt_trichotomy x y with h | h | h
    · right
      rw [← one_div]
      exact (eq_div_iff (ne_of_gt hy)).mpr (product_one A hx h he)
    · exact Or.inl h
    right
    rw [← one_div, eq_div_iff (ne_of_gt hy), mul_comm]
    exact product_one A hy h he.symm
  rintro (rfl | rfl)
  · rfl
  exact (A.reciprocal_sym y hy).symm

theorem substitution (A : AdmissibleCost) {x z y : ℝ}
    (hx : 0 < x) (hz : 0 < z) (he : A.J x = A.J z) (hy : 0 < y) :
    A.J (x*y) + A.J (x/y) = A.J (z*y) + A.J (z/y) := by
  rcases (fiber_iff A hx hz).mp he with h | h
  · rw [h]
  rw [h, show z⁻¹ * y = (z / y)⁻¹ by field_simp,
    show z⁻¹ / y = (z * y)⁻¹ by field_simp,
    ← A.reciprocal_sym _ (div_pos hz hy),
    ← A.reciprocal_sym _ (mul_pos hz hy), add_comm]

/-- Each of the two composition fields asks for a witness at one pair. -/
def replaceCost (L : ZeroParameterComparisonLedger) (A : AdmissibleCost) :
    ZeroParameterComparisonLedger where
  Carrier := L.Carrier
  carrier_nonempty := L.carrier_nonempty
  carrier_countable := L.carrier_countable
  cost := A
  charge := L.charge
  no_free_knobs := L.no_free_knobs
  cost_sufficient := fun _ _ _ hx hz he hy => substitution A hx hz he hy
  has_composition := fun x y _ _ => ⟨fun _ _ => A.J (x*y) + A.J (x/y), rfl⟩
  composition_continuous := fun x y _ _ =>
    ⟨fun _ _ => A.J (x*y) + A.J (x/y), continuous_const, rfl⟩

theorem same_states (L : ZeroParameterComparisonLedger) (A : AdmissibleCost) :
    (replaceCost L A).Carrier = L.Carrier ∧
    (replaceCost L A).charge.charge = L.charge.charge ∧
    (replaceCost L A).cost = A := ⟨rfl, rfl, rfl⟩

def canonical : AdmissibleCost where
  J := Cost.Jcost
  reciprocal_sym := fun _ hx => Cost.Jcost_symm hx
  unit_norm := Cost.Jcost_unit0
  strict_convex := Cost.Jcost_strictConvexOn_pos
  continuous := fun _ hx => (Cost.hasDerivAt_Jcost_pos hx).continuousAt.continuousWithinAt
  calibration := by
    have he : (fun t => Cost.Jcost (Real.exp t)) = Cost.CostAlphaLog 1 := by
      funext t
      rw [← Cost.cost_alpha_one_eq_jcost _ (Real.exp_pos t), Cost.CostAlpha, Real.log_exp]
    rw [he]
    exact Cost.costAlphaLog_unit_curvature 1 one_ne_zero

theorem canonical_law (L : ZeroParameterComparisonLedger) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    let J := (replaceCost L canonical).cost.J
    J (x*y) + J (x/y) = 2*J x + 2*J y + 2*J x*J y :=
  Cost.dalembert_identity hx hy

end
end RecognitionPhysics.Derivation.Foundation.CostRepresentatives
