import RecognitionPhysics.Derivation.Foundation.DAlembert.LedgerFactorization
import RecognitionPhysics.Derivation.Foundation.DAlembert.WLOGAlphaOne
import RecognitionPhysics.Derivation.Cost.Convexity
import RecognitionPhysics.Cost.Classification

/-! # Comparison laws on attainable costs

An admissible cost takes exactly the nonnegative values on positive ratios.
The ledger substitution rule defines a common comparison law there. We isolate
two further conditions which together characterize the canonical cost.
-/

namespace RecognitionPhysics.Derivation.Foundation.AttainedCosts

open Filter Topology LedgerCanonicality DAlembert.LedgerFactorization
noncomputable section

theorem strict_above (A : AdmissibleCost) {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    0 < A.J x := by
  have hdiff : x ≠ x⁻¹ := by
    intro he
    have hh : x * x = 1 := by nth_rw 1 [he]; exact inv_mul_cancel₀ (ne_of_gt hx)
    apply hne
    nlinarith
  have h1 : 0 < 1 / (x + 1) := by positivity
  have h2 : 0 < x / (x + 1) := by positivity
  have hab : 1 / (x + 1) + x / (x + 1) = 1 := by field_simp; ring
  have hm : 1 / (x + 1) * x + x / (x + 1) * x⁻¹ = 1 := by field_simp
  have H := A.strict_convex.2 (show x ∈ Set.Ioi 0 from hx)
    (show x⁻¹ ∈ Set.Ioi 0 from inv_pos.mpr hx) hdiff h1 h2 hab
  simp only [smul_eq_mul] at H
  rwa [hm, A.unit_norm, ← A.reciprocal_sym x hx, ← add_mul, hab, one_mul] at H

theorem nonneg (A : AdmissibleCost) {x : ℝ} (hx : 0 < x) : 0 ≤ A.J x := by
  by_cases h : x = 1
  · rw [h, A.unit_norm]
  exact (strict_above A hx h).le

theorem range_iff (A : AdmissibleCost) (u : ℝ) :
    (∃ x : ℝ, 0 < x ∧ A.J x = u) ↔ 0 ≤ u := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact nonneg A hx
  intro hu
  have hj : 0 < A.J 2 := strict_above A (by norm_num) (by norm_num)
  let a := A.J 2 / (A.J 2 + u)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one (by positivity : 0 < A.J 2 + u)).mpr
    (le_add_of_nonneg_right hu))
  let z := 1 + 1 / a
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hzpos : 0 < z := lt_of_lt_of_le one_pos hz
  have hm : a * z + (1 - a) * 1 = 2 := by unfold z; field_simp; ring
  have H := A.strict_convex.convexOn.2 (show z ∈ Set.Ioi 0 from hzpos)
    (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr (by norm_num)) ha.le hb (by ring)
  simp only [smul_eq_mul, hm, A.unit_norm, mul_zero, add_zero] at H
  have hub : u ≤ A.J z := by
    unfold a at H
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at H
    apply le_of_mul_le_mul_left _ hj
    nlinarith
  have iv := intermediate_value_Icc hz (A.continuous.mono
    (show Set.Icc 1 z ⊆ Set.Ioi 0 from fun _ h => lt_of_lt_of_le one_pos h.1))
  obtain ⟨x, hx, h⟩ := iv (show u ∈ Set.Icc (A.J 1) (A.J z) from
    ⟨by rwa [A.unit_norm], hub⟩)
  exact ⟨x, lt_of_lt_of_le one_pos hx.1, h⟩

theorem no_full_range (A : AdmissibleCost) :
    ¬ ∀ u : ℝ, ∃ x : ℝ, 0 < x ∧ A.J x = u := by
  intro h
  have := (range_iff A (-1)).mp (h _)
  norm_num at this

theorem swap (A : AdmissibleCost) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A.J (x * y) + A.J (x / y) = A.J (y * x) + A.J (y / x) := by
  rw [mul_comm x y, A.reciprocal_sym (x / y) (div_pos hx hy), inv_div]

/-- Equal costs may be substituted in either position. Each cost gets a
single representative. The choice outside the attained range is immaterial. -/
def shared (L : ZeroParameterComparisonLedger) : ContextualSubstitutivity L.cost.J := by
  let f := fun u : ℝ => if h : 0 ≤ u then
    Classical.choose ((range_iff L.cost u).mpr h) else 1
  have hf : ∀ x : ℝ, 0 < x → 0 < f (L.cost.J x) ∧ L.cost.J (f (L.cost.J x)) = L.cost.J x := by
    intro x hx
    have h := nonneg L.cost hx
    simp only [f, dif_pos h]
    exact Classical.choose_spec ((range_iff L.cost _).mpr h)
  refine ⟨fun u v => L.cost.J (f u * f v) + L.cost.J (f u / f v), ?_⟩
  intro x y hx hy
  obtain ⟨hfx, ex⟩ := hf x hx
  obtain ⟨hfy, ey⟩ := hf y hy
  exact (L.cost_sufficient _ _ _ hx hfx ex.symm hy).trans
    ((swap L.cost hfx hy).trans ((L.cost_sufficient _ _ _ hy hfy ey.symm hfx).trans
      (swap L.cost hfy hfx)))

theorem same_on_range (A : AdmissibleCost) (S T : ContextualSubstitutivity A.J)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : S.combiner u v = T.combiner u v := by
  obtain ⟨x, hx, rfl⟩ := (range_iff A u).mpr hu
  obtain ⟨y, hy, rfl⟩ := (range_iff A v).mpr hv
  rw [← S.factors x y hx hy, ← T.factors x y hx hy]

def AffineOnCosts (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → ∃ a b : ℝ, ∀ v : ℝ, 0 ≤ v → P u v = a * v + b

theorem formula (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    (ha : AffineOnCosts S.combiner) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    S.combiner u v = 2 * u + 2 * v + (S.combiner 1 1 - 4) * u * v := by
  have row : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      S.combiner r s = (S.combiner r 1 - 2 * r) * s + 2 * r := by
    intro r s hr hs
    obtain ⟨a, b, h⟩ := ha r hr
    obtain ⟨x, hx, ex⟩ := (range_iff A r).mpr hr
    have h0 := S.factors x 1 hx one_pos
    rw [mul_one, div_one, A.unit_norm, ex, h 0 le_rfl, mul_zero, zero_add] at h0
    rw [h s hs, h 1 zero_le_one, ← h0]
    ring
  have hsym : S.combiner u 1 = S.combiner 1 u := by
    obtain ⟨x, hx, ex⟩ := (range_iff A u).mpr hu
    obtain ⟨y, hy, ey⟩ := (range_iff A 1).mpr zero_le_one
    rw [← ex, ← ey, ← S.factors x y hx hy, ← S.factors y x hy hx]
    exact swap A hx hy
  rw [row u v hu hv, hsym, row 1 u zero_le_one hu]
  ring

theorem canonical_iff (A : AdmissibleCost) (S : ContextualSubstitutivity A.J) :
    (∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x) ↔
      AffineOnCosts S.combiner ∧ S.combiner 1 1 = 6 := by
  constructor
  · intro h
    have hp : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → S.combiner u v = 2*u + 2*v + 2*u*v := by
      intro u v hu hv
      obtain ⟨x, hx, rfl⟩ := (range_iff A u).mpr hu
      obtain ⟨y, hy, rfl⟩ := (range_iff A v).mpr hv
      rw [← S.factors x y hx hy, h _ (mul_pos hx hy), h _ (div_pos hx hy), h x hx, h y hy]
      exact Cost.dalembert_identity hx hy
    constructor
    · intro u hu
      refine ⟨2 + 2*u, 2*u, ?_⟩
      intro v hv
      rw [hp u v hu hv]
      ring
    · rw [hp 1 1 zero_le_one zero_le_one]
      norm_num
  rintro ⟨ha, hd⟩
  let H : ℝ → ℝ := fun t => A.J (Real.exp t) + 1
  have h0 : H 0 = 1 := by simp only [H, Real.exp_zero, A.unit_norm, zero_add]
  have hc : Continuous H :=
    (A.continuous.comp_continuous Real.continuous_exp (fun x => Real.exp_pos x)).add continuous_const
  have hd2 : deriv (deriv H) 0 = 1 := by
    have de : deriv H = deriv (fun t => A.J (Real.exp t)) := by
      funext t
      unfold H
      rw [deriv_add_const]
    rw [de]
    exact A.calibration
  have hda : ∀ t s : ℝ, H (t + s) + H (t - s) = 2 * H t * H s := by
    intro t s
    have ht := Real.exp_pos t
    have hs := Real.exp_pos s
    have hf := S.factors _ _ ht hs
    rw [formula A S ha (nonneg A ht) (nonneg A hs), hd] at hf
    simp only [H, Real.exp_add, Real.exp_sub]
    linarith
  intro x hx
  have h := RecognitionPhysics.Cost.FunctionalEquation.dAlembert_cosh_of_deriv2
    H h0 hc hda hd2 (Real.log x)
  simp only [H, Real.exp_log hx] at h
  have hj := Cost.Jcost_exp_cosh (Real.log x)
  rw [Real.exp_log hx] at hj
  linarith

theorem ledger_iff (L : ZeroParameterComparisonLedger) :
    (∀ x : ℝ, 0 < x → L.cost.J x = Cost.Jcost x) ↔
      AffineOnCosts (shared L).combiner ∧ (shared L).combiner 1 1 = 6 :=
  canonical_iff L.cost (shared L)

/-- Leave costs up to a threshold unchanged, then increase them quadratically. -/
def bend (r u : ℝ) := u + (max 0 (u - r)) ^ 2 / 2

theorem bend_mono (r : ℝ) : StrictMono (bend r) := by
  intro u v huv
  have hs := pow_le_pow_left₀ (le_max_left (0 : ℝ) (u - r))
    (max_le_max_left 0 (sub_le_sub_right huv.le r)) 2
  unfold bend
  linarith

theorem bend_convex (r : ℝ) : ConvexOn ℝ Set.univ (bend r) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  let U := max 0 (u - r)
  let V := max 0 (v - r)
  have hU : 0 ≤ a * U := mul_nonneg ha (le_max_left _ _)
  have hV : 0 ≤ b * V := mul_nonneg hb (le_max_left _ _)
  have he : max 0 (a*u+b*v-r) ≤ a*U + b*V := by
    refine max_le (add_nonneg hU hV) ?_
    have hu : a*(u-r) ≤ a*U := mul_le_mul_of_nonneg_left (le_max_right _ _) ha
    have hv : b*(v-r) ≤ b*V := mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    nlinarith [congrArg (fun t : ℝ => t*r) hab]
  have hsq := pow_le_pow_left₀ (le_max_left 0 _) he 2
  have hvar : 0 ≤ a*U^2 + b*V^2 - (a*U+b*V)^2 := by
    rw [show a*U^2 + b*V^2 - (a*U+b*V)^2 =
      a*b*(U-V)^2 + (1-(a+b))*(a*U^2+b*V^2) by ring, hab]
    simpa using mul_nonneg (mul_nonneg ha hb) (sq_nonneg (U - V))
  change a*u + b*v + (max 0 (a*u+b*v-r))^2 / 2 ≤ a*(u+U^2/2) + b*(v+V^2/2)
  linarith

theorem at_zero {x : ℝ} (hx : 0 < x) :
    bend 0 (Cost.Jcost x) = Cost.Jcost (x^2) / 4 := by
  have hd := Cost.dalembert_identity hx hx
  rw [div_self (ne_of_gt hx), Cost.Jcost_unit0, ← pow_two] at hd
  unfold bend
  rw [sub_zero, max_eq_right (Cost.Jcost_nonneg hx)]
  linarith

theorem scale_two {x : ℝ} (hx : 0 < x) :
    bend 0 (Cost.Jcost x) = Cost.CostAlpha 2 x := by
  rw [at_zero hx, Cost.cost_alpha_rescaling 2 x hx, Real.rpow_two]
  ring

theorem curvature (r : ℝ) (hr : 0 ≤ r) :
    deriv (deriv (fun t => bend r (Cost.Jcost (Real.exp t)))) 0 = 1 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have h : (fun t => bend 0 (Cost.Jcost (Real.exp t))) = Cost.CostAlphaLog 2 := by
      funext t
      rw [scale_two (Real.exp_pos t), Cost.CostAlpha, Real.log_exp]
    rw [h]
    exact Cost.costAlphaLog_unit_curvature 2 (by norm_num)
  have hc : Continuous (fun t => Cost.Jcost (Real.exp t)) := by
    simp_rw [Cost.Jcost_exp_cosh]
    fun_prop
  have hn : ∀ᶠ t in nhds (0 : ℝ), Cost.Jcost (Real.exp t) < r :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [Cost.Jcost_unit0] using hp))
  have he : (fun t => bend r (Cost.Jcost (Real.exp t))) =ᶠ[nhds (0 : ℝ)]
      Cost.CostAlphaLog 1 := by
    filter_upwards [hn] with t ht
    rw [bend, max_eq_left (sub_nonpos.mpr ht.le)]
    rw [Cost.Jcost_exp_cosh]
    norm_num [Cost.CostAlphaLog]
  rw [he.deriv.deriv.eq_of_nhds]
  exact Cost.costAlphaLog_unit_curvature 1 one_ne_zero

def bent (r : ℝ) (hr : 0 ≤ r) : AdmissibleCost where
  J x := bend r (Cost.Jcost x)
  reciprocal_sym x hx := by rw [Cost.Jcost_symm hx]
  unit_norm := by simp [Cost.Jcost_unit0, bend, max_eq_left (neg_nonpos.mpr hr)]
  strict_convex := by
    refine ⟨Cost.Jcost_strictConvexOn_pos.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    exact (bend_mono r (Cost.Jcost_strictConvexOn_pos.2 hx hy hxy ha hb hab)).trans_le
      ((bend_convex r).2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab)
  continuous := by
    have hc : ContinuousOn Cost.Jcost (Set.Ioi 0) := by
      intro x hx
      exact (Cost.hasDerivAt_Jcost_pos hx).continuousAt.continuousWithinAt
    exact (show Continuous (bend r) from by unfold bend; fun_prop).comp_continuousOn hc
  calibration := curvature r hr

def exampleLedger (r : ℝ) (hr : 0 ≤ r) : ZeroParameterComparisonLedger where
  Carrier := ℕ
  carrier_nonempty := ⟨0⟩
  carrier_countable := ⟨id, Function.surjective_id⟩
  cost := bent r hr
  charge := ⟨fun _ => 0⟩
  no_free_knobs := fun _ hi => not_countable (α := ℝ) hi.countable
  cost_sufficient := by
    intro x z y hx hz h hy
    have hj : Cost.Jcost x = Cost.Jcost z := (bend_mono r).injective h
    unfold Cost.Jcost at hj
    field_simp at hj
    have hf : (x - z)*(x*z-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with he | he
    · rw [sub_eq_zero.mp he]
    have hxz : x = z⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff (ne_of_gt hz)).mpr (sub_eq_zero.mp he)
    rw [hxz, show z⁻¹ * y = (z / y)⁻¹ by field_simp,
      show z⁻¹ / y = (z * y)⁻¹ by field_simp,
      ← (bent r hr).reciprocal_sym _ (div_pos hz hy),
      ← (bent r hr).reciprocal_sym _ (mul_pos hz hy), add_comm]
  has_composition := by
    intro x y _ _
    exact ⟨fun _ _ => (bent r hr).J (x*y) + (bent r hr).J (x/y), rfl⟩
  composition_continuous := by
    intro x y _ _
    exact ⟨fun _ _ => (bent r hr).J (x*y) + (bent r hr).J (x/y), continuous_const, rfl⟩

theorem diagonal_independent :
    ∃ L : ZeroParameterComparisonLedger, AffineOnCosts (shared L).combiner ∧
    (shared L).combiner 1 1 = 12 ∧ L.cost.J 2 = 9/32 ∧ L.cost.J 2 ≠ Cost.Jcost 2 := by
  let L := exampleLedger 0 le_rfl
  have hb : ∀ x : ℝ, 0 < x → L.cost.J x = Cost.Jcost (x^2) / 4 := fun _ hx => at_zero hx
  have hp : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (shared L).combiner u v = 2*u + 2*v + 8*u*v := by
    intro u v hu hv
    obtain ⟨x, hx, rfl⟩ := (range_iff L.cost u).mpr hu
    obtain ⟨y, hy, rfl⟩ := (range_iff L.cost v).mpr hv
    rw [← (shared L).factors x y hx hy, hb _ (mul_pos hx hy), hb _ (div_pos hx hy),
      hb _ hx, hb _ hy, mul_pow, div_pow]
    have h := Cost.dalembert_identity (pow_pos hx 2) (pow_pos hy 2)
    linarith
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro u hu
    refine ⟨2 + 8*u, 2*u, ?_⟩
    intro v hv
    rw [hp u v hu hv]
    ring
  · rw [hp 1 1 zero_le_one zero_le_one]
    norm_num
  · rw [hb 2 (by norm_num)]
    norm_num [Cost.Jcost]
  · rw [hb 2 (by norm_num)]
    norm_num [Cost.Jcost]

theorem affinity_independent :
    ∃ L : ZeroParameterComparisonLedger, (shared L).combiner 1 1 = 6 ∧
    ¬ AffineOnCosts (shared L).combiner ∧ L.cost.J 16 ≠ Cost.Jcost 16 := by
  let L := exampleLedger 6 (by norm_num)
  have hd : (shared L).combiner 1 1 = 6 := by
    obtain ⟨x, hx1, h⟩ := Cost.Jcost_surjective_on_nonneg 1 zero_le_one
    have hx : 0 < x := lt_of_lt_of_le one_pos hx1
    have he : L.cost.J x = 1 := by
      change bend 6 (Cost.Jcost x) = 1
      norm_num [bend, h]
    have hj := Cost.dalembert_identity hx hx
    rw [div_self (ne_of_gt hx), h, Cost.Jcost_unit0] at hj
    have he2 : Cost.Jcost (x*x) = 6 := by linarith
    rw [← he, ← (shared L).factors x x hx hx, div_self (ne_of_gt hx), L.cost.unit_norm]
    change bend 6 (Cost.Jcost (x*x)) + 0 = 6
    norm_num [he2, bend]
  have hn : L.cost.J 16 ≠ Cost.Jcost 16 := by
    change bend 6 (Cost.Jcost 16) ≠ Cost.Jcost 16
    norm_num [Cost.Jcost, bend]
  exact ⟨L, hd, fun ha => hn ((ledger_iff L).mpr ⟨ha, hd⟩ 16 (by norm_num)), hn⟩

end
end RecognitionPhysics.Derivation.Foundation.AttainedCosts
