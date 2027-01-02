import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation
import RecognitionPhysics.Derivation.Foundation.AttainedCosts

/-! # What fixes the coefficient in a comparison law?

Route independence asks for a symmetric quadratic combiner. The six laws
fix its form, leaving one coefficient determined by the comparison.
A single nonzero-cost diagonal test fixes the canonical coefficient.
Calibration of curvature by itself does not supply that test.
-/

namespace RecognitionPhysics.Derivation.Foundation.LogicComposition

open LogicAsFunctionalEquation DAlembert.Inevitability
open LedgerCanonicality AttainedCosts Cost.FunctionalEquation

noncomputable section

/-- The comparison of two positive levels through their ratio. -/
def ratio (F : ℝ → ℝ) : ComparisonOperator := fun x y => F (x / y)

theorem derived_ratio (F : ℝ → ℝ) : derivedCost (ratio F) = F := by
  funext x
  simp only [derivedCost,ratio,div_one]

def Coefficient (F : ℝ → ℝ) (c : ℝ) : Prop :=
  HasMultiplicativeConsistency F (fun u v => 2*u + 2*v + c*u*v)

theorem coefficient_unique {F : ℝ → ℝ} {a b : ℝ} (ha : Coefficient F a)
    (hb : Coefficient F b) {x : ℝ} (hx : 0 < x) (hn : F x ≠ 0) : a = b := by
  have he : (a-b) * F x * F x = 0 := by
    linear_combination hb x x hx hx - ha x x hx hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)).resolve_right hn)

theorem unique_coefficient {C : ComparisonOperator} (h : SatisfiesLawsOfLogic C) :
    ∃! c, Coefficient (derivedCost C) c := by
  obtain ⟨P,c,hp,he⟩ := RCL_is_unique_functional_form_of_logic C h
  have hc : Coefficient (derivedCost C) c := by
    intro x y hx hy
    exact (hp x y hx hy).trans (he _ _)
  obtain ⟨x,hx,hn⟩ := h.non_trivial
  exact ⟨c,hc,fun _ hd => coefficient_unique hd hc hx hn⟩

theorem composition_iff {F : ℝ → ℝ} {c x : ℝ} (hc : Coefficient F c)
    (hx : 0 < x) (hn : F x ≠ 0) : SatisfiesCompositionLaw F ↔ c = 2 := by
  constructor
  · intro h
    apply coefficient_unique hc _ hx hn
    intro u v hu hv
    rw [h u v hu hv]
    ring
  · rintro rfl u v hu hv
    rw [hc u v hu hv]
    ring

theorem ledger_coefficient (L : ZeroParameterComparisonLedger)
    (ha : AffineOnCosts (shared L).combiner) :
    Coefficient L.cost.J ((shared L).combiner 1 1 - 4) := by
  intro x y hx hy
  rw [(shared L).factors x y hx hy]
  exact formula L.cost (shared L) ha (nonneg L.cost hx) (nonneg L.cost hy)

/-- The rule is required only at attained costs. The polynomial in
RouteIndependence is a globally symmetric extension from that range. -/
theorem ratio_laws (L : ZeroParameterComparisonLedger)
    (ha : AffineOnCosts (shared L).combiner) :
    SatisfiesLawsOfLogic (ratio L.cost.J) := by
  constructor
  · intro x hx
    rw [ratio,div_self hx.ne',L.cost.unit_norm]
  · intro x y hx hy
    rw [ratio,ratio,L.cost.reciprocal_sym (x/y) (div_pos hx hy),inv_div]
  · have hc : ContinuousOn (fun z : ℝ × ℝ => z.1 / z.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuous_fst.continuousOn.div continuous_snd.continuousOn
        (fun _ hz => ne_of_gt hz.2)
    exact L.cost.continuous.comp hc (fun _ hz => Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp hz.1) (Set.mem_Ioi.mp hz.2)))
  · intro x y a _ _ h
    rw [ratio,ratio,mul_div_mul_left _ _ h.ne']
  · unfold RouteIndependence
    rw [derived_ratio]
    let c := (shared L).combiner 1 1 - 4
    refine ⟨fun u v => 2*u + 2*v + c*u*v, ⟨0,2,2,c,0,0,?_⟩,?_,ledger_coefficient L ha⟩
    · intro u v
      ring
    · intro u v
      ring
  · unfold NonTrivial
    rw [derived_ratio]
    exact ⟨2,by norm_num,(strict_above L.cost (by norm_num) (by norm_num)).ne'⟩

/-- Every attained nonzero cost tests the same coefficient on the diagonal. -/
theorem one_diagonal {C : ComparisonOperator} (h : SatisfiesLawsOfLogic C) {x : ℝ}
    (hx : 0 < x) (hn : derivedCost C x ≠ 0) :
    SatisfiesCompositionLaw (derivedCost C) ↔
      derivedCost C (x*x) = 4 * derivedCost C x + 2 * (derivedCost C x)^2 := by
  obtain ⟨c,hc,_⟩ := unique_coefficient h
  constructor
  · intro hs
    have he := hs x x hx hx
    rw [div_self hx.ne',show derivedCost C 1 = 0 from h.identity _ one_pos] at he
    linarith
  intro hd
  apply (composition_iff hc hx hn).mpr
  have he := hc x x hx hx
  rw [div_self hx.ne',show derivedCost C 1 = 0 from h.identity _ one_pos] at he
  have hz : (c-2) * derivedCost C x * derivedCost C x = 0 := by
    linear_combination hd - he
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)).resolve_right hn)

/-- In the calibrated logic bundle, the composition law is exactly the
condition selecting the canonical cost on positive ratios. -/
theorem canonical_iff_composition {C : ComparisonOperator} (h : SatisfiesLawsOfLogic C)
    (hk : IsCalibrated (derivedCost C)) :
    (∀ x : ℝ, 0 < x → derivedCost C x = Cost.Jcost x) ↔
      SatisfiesCompositionLaw (derivedCost C) := by
  constructor
  · intro he x y hx hy
    rw [he _ (mul_pos hx hy),he _ (div_pos hx hy),he x hx,he y hy,Cost.dalembert_identity hx hy]
    ring
  intro hs
  let F := derivedCost C
  let K := fun t => F (Real.exp t) + 1
  have h0 : K 0 = 1 := by
    simp only [K,F,Real.exp_zero,show derivedCost C 1 = 0 from h.identity _ one_pos,zero_add]
  have hc : Continuous K :=
    ((excluded_middle_implies_continuous C h.excluded_middle).comp_continuous
      Real.continuous_exp (fun t => Real.exp_pos t)).add continuous_const
  have he : ∀ t s, K (t+s) + K (t-s) = 2 * K t * K s := by
    intro t s
    simp only [K,F,Real.exp_add,Real.exp_sub]
    linarith only [hs _ _ (Real.exp_pos t) (Real.exp_pos s)]
  have hd : deriv (deriv K) 0 = 1 := by
    have hf : deriv K = deriv (fun t => F (Real.exp t)) := by
      funext t
      unfold K
      rw [deriv_add_const]
    rw [hf]
    exact hk
  intro x hx
  have ha := RecognitionPhysics.Cost.FunctionalEquation.dAlembert_cosh_of_deriv2
    K h0 hc he hd (Real.log x)
  simp only [K,F,Real.exp_log hx] at ha
  have hj := Cost.Jcost_exp_cosh (Real.log x)
  rw [Real.exp_log hx] at hj
  linarith


/-- For comparison ledgers, the logic bundle on ratios is equivalent to
affinity of the shared rule on the actual range of costs. -/
theorem laws_iff_affine (L : ZeroParameterComparisonLedger) :
    SatisfiesLawsOfLogic (ratio L.cost.J) ↔ AffineOnCosts (shared L).combiner := by
  refine ⟨?_,ratio_laws L⟩
  intro h
  obtain ⟨c,hc,_⟩ := unique_coefficient h
  rw [derived_ratio] at hc
  intro u hu
  refine ⟨2 + c*u,2*u,?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := (range_iff L.cost u).mpr hu
  obtain ⟨y,hy,rfl⟩ := (range_iff L.cost v).mpr hv
  rw [← (shared L).factors x y hx hy,hc x y hx hy]
  ring

theorem diagonal_iff (L : ZeroParameterComparisonLedger)
    (h : SatisfiesLawsOfLogic (ratio L.cost.J)) :
    SatisfiesCompositionLaw (derivedCost (ratio L.cost.J)) ↔
      (shared L).combiner 1 1 = 6 := by
  have ha := (laws_iff_affine L).mp h
  have hn : L.cost.J 2 ≠ 0 := (strict_above L.cost (by norm_num) (by norm_num)).ne'
  rw [derived_ratio,composition_iff (ledger_coefficient L ha) (by norm_num) hn]
  constructor <;> intro he <;> linarith

/-- One ledger witnesses all six laws, the stated calibration, a noncanonical
coefficient, failure of canonical composition, and a numerical discrepancy. -/
theorem calibrated_counterexample :
    ∃ (L : ZeroParameterComparisonLedger) (C : ComparisonOperator),
      C = ratio L.cost.J ∧
      SatisfiesLawsOfLogic C ∧
      IsCalibrated (derivedCost C) ∧
      Coefficient (derivedCost C) 8 ∧
      (shared L).combiner 1 1 = 12 ∧
      ¬ SatisfiesCompositionLaw (derivedCost C) ∧
      derivedCost C 2 = 9/32 ∧ derivedCost C 2 ≠ Cost.Jcost 2 := by
  obtain ⟨L,ha,hd,he,hn⟩ := diagonal_independent
  have hl := ratio_laws L ha
  refine ⟨L,ratio L.cost.J,rfl,hl,?_,?_,hd,?_,?_,?_⟩
  · rw [derived_ratio]
    exact L.cost.calibration
  · rw [derived_ratio]
    have hc := ledger_coefficient L ha
    rw [hd,show (12 : ℝ) - 4 = 8 by norm_num] at hc
    exact hc
  · rw [diagonal_iff L hl,hd]
    norm_num
  · rwa [derived_ratio]
  · rwa [derived_ratio]

end
end RecognitionPhysics.Derivation.Foundation.LogicComposition
