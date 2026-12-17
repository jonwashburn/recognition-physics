import Mathlib

/-!
# Physical ethics on a finite bond ledger

A directed bond has a positive multiplier. Its logarithm gives signed flow,
and its recognition cost vanishes exactly at unity. Each agent reads skew and
incident cost from the same physical ledger. Summing those local costs can
count shared bonds twice.

Repair by the geometric mean preserves total log flow. On a reciprocal pair it
removes mutual skew, even when the new common multiplier differs from one.
Harm is the change in an agent's incident cost. It can be negative.

The local cost comparison `LedgerConsent` and authorship `Consents` answer
different questions. Authorship is supplied for a particular act. Neither
comparison alone decides whether an act is permitted.
-/

namespace RecognitionPhysics.Ethics

namespace Cost

/-- The recognition cost of a ratio `x > 0`: `J(x) = (x + 1/x)/2 − 1`. Zero exactly
at `x = 1` (balance), symmetric under `x ↦ 1/x`, positive elsewhere. -/
noncomputable def Jcost (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

lemma Jcost_unit0 : Jcost 1 = 0 := by
  simp [Jcost]

/-- J(x) expressed as a squared ratio: J(x) = (x-1)²/(2x). -/
lemma Jcost_eq_sq {x : ℝ} (hx : x ≠ 0) :
    Jcost x = (x - 1) ^ 2 / (2 * x) := by
  unfold Jcost
  field_simp [hx]
  ring

lemma Jcost_symm {x : ℝ} (hx : 0 < x) : Jcost x = Jcost x⁻¹ := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [Jcost_eq_sq hx0, Jcost_eq_sq (inv_ne_zero hx0)]
  field_simp [hx0]
  ring

/-- J(x) ≥ 0 for positive x (AM-GM inequality) -/
lemma Jcost_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Jcost x := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [Jcost_eq_sq hx0]
  positivity

/-- J(x) > 0 for x ≠ 1 and x > 0. -/
lemma Jcost_pos_of_ne_one (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) : 0 < Jcost x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [Jcost_eq_sq hx0]
  apply div_pos
  · have hne : (x - 1) ≠ 0 := sub_ne_zero.mpr hx1
    exact sq_pos_of_ne_zero hne
  · have h2 : (0 : ℝ) < 2 := by norm_num
    exact mul_pos h2 hx

/-- J(x) = 0 iff x = 1, for positive x. -/
lemma Jcost_eq_zero_iff (x : ℝ) (hx : 0 < x) : Jcost x = 0 ↔ x = 1 := by
  constructor
  · intro h
    by_contra h1
    exact absurd h (ne_of_gt (Jcost_pos_of_ne_one x hx h1))
  · intro h
    rw [h]
    exact Jcost_unit0

end Cost

namespace BondConservation
open Cost
noncomputable section

abbrev BondId := ℕ

abbrev AgentId := ℕ

structure BondLedger where
  /-- Finite set of active bonds. -/
  bonds : Finset BondId
  /-- Recognition multiplier of each bond (only values on `bonds` matter). -/
  mult : BondId → ℝ
  /-- Source agent of each directed bond. -/
  src : BondId → AgentId
  /-- Destination agent of each directed bond. -/
  dst : BondId → AgentId
  /-- Positivity on the active set. -/
  mult_pos : ∀ {b}, b ∈ bonds → 0 < mult b

namespace BondLedger

def cost (L : BondLedger) : ℝ :=
  L.bonds.sum (fun b => Jcost (L.mult b))

/-- A ledger is balanced when every active multiplier is unity. This is the
bond-layer statement `σ_abs = 0`. -/
def Balanced (L : BondLedger) : Prop :=
  ∀ b ∈ L.bonds, L.mult b = 1

/-- Signed log-flow of a bond. -/
def logFlow (L : BondLedger) (b : BondId) : ℝ :=
  Real.log (L.mult b)

/-- Pairwise reciprocity skew between agents `i` and `j`:
`σ_ij = Σ_{b : i→j} ln x_b − Σ_{b : j→i} ln x_b`. -/
def pairSkew (L : BondLedger) (i j : AgentId) : ℝ :=
  (L.bonds.filter (fun b => L.src b = i ∧ L.dst b = j)).sum (fun b => L.logFlow b) -
    (L.bonds.filter (fun b => L.src b = j ∧ L.dst b = i)).sum (fun b => L.logFlow b)

/-- Total absolute skew: `Σ_{b active} |ln x_b|`. -/
def skewAbs (L : BondLedger) : ℝ :=
  L.bonds.sum (fun b => |Real.log (L.mult b)|)

/-! ## Basic cost facts -/

theorem cost_nonneg (L : BondLedger) : 0 ≤ L.cost := by
  refine Finset.sum_nonneg ?_
  intro b hb
  exact Jcost_nonneg (L.mult_pos hb)

/-- Zero cost forces every active multiplier to be one. -/
theorem cost_eq_zero_iff_balanced (L : BondLedger) :
    L.cost = 0 ↔ L.Balanced := by
  constructor
  · intro h0 b hb
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun c hc => Jcost_nonneg (L.mult_pos hc))).mp h0
    exact (Jcost_eq_zero_iff (L.mult b) (L.mult_pos hb)).mp (hall b hb)
  · intro hbal
    refine Finset.sum_eq_zero ?_
    intro b hb
    rw [hbal b hb]
    exact Jcost_unit0

/-- An unbalanced ledger has strictly positive cost. -/
theorem cost_pos_of_not_balanced (L : BondLedger) (h : ¬ L.Balanced) :
    0 < L.cost := by
  rcases lt_or_eq_of_le (cost_nonneg L) with hlt | heq
  · exact hlt
  · exact absurd ((cost_eq_zero_iff_balanced L).mp heq.symm) h

/-- Absolute skew vanishes exactly on balanced ledgers. -/
theorem skewAbs_eq_zero_iff_balanced (L : BondLedger) :
    L.skewAbs = 0 ↔ L.Balanced := by
  constructor
  · intro h0 b hb
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun c _ => abs_nonneg (Real.log (L.mult c)))).mp h0
    have hlog : Real.log (L.mult b) = 0 := abs_eq_zero.mp (hall b hb)
    exact Real.exp_log (L.mult_pos hb) ▸ (by rw [hlog, Real.exp_zero])
  · intro hbal
    refine Finset.sum_eq_zero ?_
    intro b hb
    rw [hbal b hb]
    simp

/-- Pairwise skew is antisymmetric in the agents. -/
theorem pairSkew_antisymm (L : BondLedger) (i j : AgentId) :
    L.pairSkew i j = - L.pairSkew j i := by
  unfold pairSkew
  ring

/-- Balanced ledgers have zero pairwise skew between every pair of agents. -/
theorem pairSkew_eq_zero_of_balanced (L : BondLedger) (h : L.Balanced)
    (i j : AgentId) : L.pairSkew i j = 0 := by
  unfold pairSkew
  have hzero : ∀ (P : BondId → Prop) [DecidablePred P],
      (L.bonds.filter (fun b => P b)).sum (fun b => L.logFlow b) = 0 := by
    intro P _
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbm := Finset.mem_filter.mp hb
    unfold logFlow
    rw [h b hbm.1]
    simp
  rw [hzero, hzero]
  ring

/-! ## The two-point Jensen inequality (the Love step)

`J(x) + J(y) ≥ 2 J(√(xy))`, with equality iff `x = y`. Equilibrating a
reciprocal pair to its geometric mean conserves the product (total
log-flow) and weakly lowers cost, strictly so off the diagonal. -/

/-- Arithmetic–geometric mean step: `2√(xy) ≤ x + y` for positive reals. -/
private lemma two_sqrt_mul_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  have hs := sq_nonneg (Real.sqrt x - Real.sqrt y)
  have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hyy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hmul : Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) :=
    (Real.sqrt_mul hx.le y).symm
  nlinarith [hs, hxx, hyy, hmul]

/-- Strict arithmetic–geometric mean step off the diagonal. -/
private lemma two_sqrt_mul_lt_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) : 2 * Real.sqrt (x * y) < x + y := by
  have hsne : Real.sqrt x - Real.sqrt y ≠ 0 := by
    intro h0
    exact hne (by
      have : Real.sqrt x = Real.sqrt y := by linarith [sub_eq_zero.mp h0]
      calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
        _ = Real.sqrt y ^ 2 := by rw [this]
        _ = y := Real.sq_sqrt hy.le)
  have hs : 0 < (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hyy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hmul : Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) :=
    (Real.sqrt_mul hx.le y).symm
  nlinarith [hs, hxx, hyy, hmul]

/-- The geometric mean of a positive pair is positive. -/
lemma sqrt_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < Real.sqrt (x * y) :=
  Real.sqrt_pos.mpr (mul_pos hx hy)

/-- **Two-point Jensen for J.** Equilibrating a pair of multipliers to their
geometric mean never raises total cost. -/
theorem Jcost_geom_mean_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * Jcost (Real.sqrt (x * y)) ≤ Jcost x + Jcost y := by
  -- forward direction: 2√(xy) ≤ x + y
  have h1 : 2 * Real.sqrt (x * y) ≤ x + y := two_sqrt_mul_le_add hx hy
  -- reciprocal direction: 2/√(xy) ≤ 1/x + 1/y
  have h2 : 2 * (Real.sqrt (x * y))⁻¹ ≤ x⁻¹ + y⁻¹ := by
    have hinv : (Real.sqrt (x * y))⁻¹ = Real.sqrt (x⁻¹ * y⁻¹) := by
      rw [← Real.sqrt_inv, mul_inv]
    rw [hinv]
    exact two_sqrt_mul_le_add (inv_pos.mpr hx) (inv_pos.mpr hy)
  unfold Jcost
  linarith

/-- **Strict two-point Jensen for J.** Off the diagonal, equilibration
strictly lowers total cost. -/
theorem Jcost_geom_mean_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    2 * Jcost (Real.sqrt (x * y)) < Jcost x + Jcost y := by
  have h1 : 2 * Real.sqrt (x * y) < x + y := two_sqrt_mul_lt_add hx hy hne
  have h2 : 2 * (Real.sqrt (x * y))⁻¹ ≤ x⁻¹ + y⁻¹ := by
    have hinv : (Real.sqrt (x * y))⁻¹ = Real.sqrt (x⁻¹ * y⁻¹) := by
      rw [← Real.sqrt_inv, mul_inv]
    rw [hinv]
    exact two_sqrt_mul_le_add (inv_pos.mpr hx) (inv_pos.mpr hy)
  unfold Jcost
  linarith

/-- Geometric-mean equilibration conserves the product of the pair: the
total log-flow `ln x + ln y` is invariant. This is σ-conservation for the
Love step. -/
theorem geom_mean_conserves_logflow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.sqrt (x * y)) + Real.log (Real.sqrt (x * y)) =
      Real.log x + Real.log y := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hlog : Real.log (Real.sqrt (x * y)) = Real.log (x * y) / 2 :=
    Real.log_sqrt hxy.le
  rw [hlog, Real.log_mul hx.ne' hy.ne']
  ring

/-! ## Love as a ledger operation -/

/-- Update the multiplier of a single bond. -/
def updateMult (L : BondLedger) (b : BondId) (v : ℝ) (hv : 0 < v) :
    BondLedger where
  bonds := L.bonds
  mult := Function.update L.mult b v
  src := L.src
  dst := L.dst
  mult_pos := by
    intro c hc
    by_cases hcb : c = b
    · subst hcb; simpa [Function.update_self] using hv
    · rw [Function.update_of_ne hcb]
      exact L.mult_pos hc

/-- **Love at the bond layer**: equilibrate a reciprocal bond pair to its
geometric mean. `b₁ : i→j` carries `x`, `b₂ : j→i` carries `y`; both are
replaced by `√(xy)`. -/
def equilibratePair (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) : BondLedger :=
  let g := Real.sqrt (L.mult b₁ * L.mult b₂)
  have hg : 0 < g := sqrt_mul_pos (L.mult_pos h₁) (L.mult_pos h₂)
  updateMult (updateMult L b₁ g hg) b₂ g hg

theorem equilibratePair_bonds (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) :
    (L.equilibratePair b₁ b₂ h₁ h₂).bonds = L.bonds := rfl

/-- After equilibration both bonds of the pair carry the geometric mean. -/
theorem equilibratePair_mult (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).mult b₁ = Real.sqrt (L.mult b₁ * L.mult b₂) ∧
    (L.equilibratePair b₁ b₂ h₁ h₂).mult b₂ = Real.sqrt (L.mult b₁ * L.mult b₂) := by
  constructor
  · show Function.update (Function.update L.mult b₁ _) b₂ _ b₁ = _
    rw [Function.update_of_ne hne, Function.update_self]
  · show Function.update (Function.update L.mult b₁ _) b₂ _ b₂ = _
    rw [Function.update_self]

/-- Equilibration leaves all other bonds untouched. -/
theorem equilibratePair_mult_other (L : BondLedger) (b₁ b₂ c : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds)
    (hc₁ : c ≠ b₁) (hc₂ : c ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).mult c = L.mult c := by
  show Function.update (Function.update L.mult b₁ _) b₂ _ c = _
  rw [Function.update_of_ne hc₂, Function.update_of_ne hc₁]

/-- Repair preserves the sum of the two log flows. -/
theorem equilibratePair_conserves_logflow (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).logFlow b₁ +
      (L.equilibratePair b₁ b₂ h₁ h₂).logFlow b₂ =
        L.logFlow b₁ + L.logFlow b₂ := by
  obtain ⟨hm₁, hm₂⟩ := equilibratePair_mult L b₁ b₂ h₁ h₂ hne
  unfold logFlow
  rw [hm₁, hm₂]
  exact geom_mean_conserves_logflow (L.mult_pos h₁) (L.mult_pos h₂)

/-- After equilibrating two distinct active bonds, their log-flow values have zero difference. This does not show that `BondLedger.pairSkew` between their endpoints vanishes, since other directed bonds may contribute. -/
theorem equilibrate_pair_equalizes_log_flows (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).logFlow b₁ -
      (L.equilibratePair b₁ b₂ h₁ h₂).logFlow b₂ = 0 := by
  obtain ⟨hm₁, hm₂⟩ := equilibratePair_mult L b₁ b₂ h₁ h₂ hne
  unfold logFlow
  rw [hm₁, hm₂, sub_self]

/-- Cost of an equilibrated ledger, decomposed: the pair contributes
`2·J(√(xy))`, the rest is unchanged. -/
theorem equilibratePair_cost (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).cost =
      2 * Jcost (Real.sqrt (L.mult b₁ * L.mult b₂)) +
        ((L.bonds.erase b₁).erase b₂).sum (fun b => Jcost (L.mult b)) := by
  classical
  obtain ⟨hm₁, hm₂⟩ := equilibratePair_mult L b₁ b₂ h₁ h₂ hne
  have hb₂' : b₂ ∈ L.bonds.erase b₁ := Finset.mem_erase.mpr ⟨(Ne.symm hne), h₂⟩
  unfold cost
  rw [equilibratePair_bonds]
  rw [← Finset.add_sum_erase _ _ h₁, ← Finset.add_sum_erase _ _ hb₂']
  rw [hm₁, hm₂]
  have hrest : ((L.bonds.erase b₁).erase b₂).sum
      (fun b => Jcost ((L.equilibratePair b₁ b₂ h₁ h₂).mult b)) =
      ((L.bonds.erase b₁).erase b₂).sum (fun b => Jcost (L.mult b)) := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hc₂ : c ≠ b₂ := (Finset.mem_erase.mp hc).1
    have hc₁ : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    rw [equilibratePair_mult_other L b₁ b₂ c h₁ h₂ hc₁ hc₂]
  rw [hrest]
  ring

/-- Cost of the original ledger, decomposed the same way. -/
theorem cost_pair_decomposition (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    L.cost = Jcost (L.mult b₁) + Jcost (L.mult b₂) +
      ((L.bonds.erase b₁).erase b₂).sum (fun b => Jcost (L.mult b)) := by
  classical
  have hb₂' : b₂ ∈ L.bonds.erase b₁ := Finset.mem_erase.mpr ⟨(Ne.symm hne), h₂⟩
  unfold cost
  rw [← Finset.add_sum_erase _ _ h₁, ← Finset.add_sum_erase _ _ hb₂']
  ring

/-- **Love never raises cost.** -/
theorem equilibratePair_cost_le (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).cost ≤ L.cost := by
  rw [equilibratePair_cost L b₁ b₂ h₁ h₂ hne,
      cost_pair_decomposition L b₁ b₂ h₁ h₂ hne]
  have := Jcost_geom_mean_le (L.mult_pos h₁) (L.mult_pos h₂)
  linarith

/-- Unequal inputs give a strict decrease in cost. -/
theorem equilibratePair_strictly_lowers_cost (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (hne : b₁ ≠ b₂)
    (hmult : L.mult b₁ ≠ L.mult b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).cost < L.cost := by
  rw [equilibratePair_cost L b₁ b₂ h₁ h₂ hne,
      cost_pair_decomposition L b₁ b₂ h₁ h₂ hne]
  have := Jcost_geom_mean_lt (L.mult_pos h₁) (L.mult_pos h₂) hmult
  linarith

/-- At fixed positive product, equality in the cost bound forces equal multipliers. -/
theorem geom_mean_unique_min_of_product {x y u v : ℝ} (_hx : 0 < x) (_hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hcons : u * v = x * y) :
    2 * Jcost (Real.sqrt (x * y)) ≤ Jcost u + Jcost v ∧
      (Jcost u + Jcost v = 2 * Jcost (Real.sqrt (x * y)) → u = v) := by
  have hg : Real.sqrt (u * v) = Real.sqrt (x * y) := by rw [hcons]
  constructor
  · have := Jcost_geom_mean_le hu hv
    rw [hg] at this
    exact this
  · intro heq
    by_contra hne
    have := Jcost_geom_mean_lt hu hv hne
    rw [hg] at this
    linarith

/-- Bonds incident to agent `k` (as source or destination). -/
def incidentBonds (L : BondLedger) (k : AgentId) : Finset BondId :=
  L.bonds.filter (fun b => L.src b = k ∨ L.dst b = k)

/-- Agent-local recognition cost: J-cost summed over incident bonds. -/
def agentCost (L : BondLedger) (k : AgentId) : ℝ :=
  (L.incidentBonds k).sum (fun b => Jcost (L.mult b))

/-- Equilibration preserves bond topology and endpoints, hence incidence. -/
theorem equilibratePair_incidentBonds (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (k : AgentId) :
    (L.equilibratePair b₁ b₂ h₁ h₂).incidentBonds k = L.incidentBonds k := rfl

/-- **No harm to third parties.** Any agent incident to neither bond of the
equilibrated pair has exactly unchanged local cost. Love acts only on the
pair it equilibrates. -/
theorem equilibratePair_no_third_party_harm (L : BondLedger) (b₁ b₂ : BondId)
    (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds) (k : AgentId)
    (hk : ∀ b ∈ L.incidentBonds k, b ≠ b₁ ∧ b ≠ b₂) :
    (L.equilibratePair b₁ b₂ h₁ h₂).agentCost k = L.agentCost k := by
  unfold agentCost
  rw [equilibratePair_incidentBonds]
  refine Finset.sum_congr rfl ?_
  intro c hc
  obtain ⟨hc₁, hc₂⟩ := hk c hc
  rw [equilibratePair_mult_other L b₁ b₂ c h₁ h₂ hc₁ hc₂]

/-- **Joint benefit to the pair.** Any agent incident to both bonds of an
unequilibrated pair (in particular both participants of a reciprocal pair)
sees its local cost strictly decrease under Love. -/
theorem equilibratePair_lowers_participant_cost (L : BondLedger)
    (b₁ b₂ : BondId) (h₁ : b₁ ∈ L.bonds) (h₂ : b₂ ∈ L.bonds)
    (hne : b₁ ≠ b₂) (hmult : L.mult b₁ ≠ L.mult b₂) (k : AgentId)
    (hk₁ : b₁ ∈ L.incidentBonds k) (hk₂ : b₂ ∈ L.incidentBonds k) :
    (L.equilibratePair b₁ b₂ h₁ h₂).agentCost k < L.agentCost k := by
  classical
  obtain ⟨hm₁, hm₂⟩ := equilibratePair_mult L b₁ b₂ h₁ h₂ hne
  have hk₂' : b₂ ∈ (L.incidentBonds k).erase b₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, hk₂⟩
  unfold agentCost
  rw [equilibratePair_incidentBonds]
  rw [← Finset.add_sum_erase _ _ hk₁, ← Finset.add_sum_erase _ _ hk₂']
  rw [← Finset.add_sum_erase _ (fun b => Jcost (L.mult b)) hk₁,
      ← Finset.add_sum_erase _ (fun b => Jcost (L.mult b)) hk₂']
  have hrest : (((L.incidentBonds k).erase b₁).erase b₂).sum
      (fun b => Jcost ((L.equilibratePair b₁ b₂ h₁ h₂).mult b)) =
      (((L.incidentBonds k).erase b₁).erase b₂).sum
        (fun b => Jcost (L.mult b)) := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hc₂ : c ≠ b₂ := (Finset.mem_erase.mp hc).1
    have hc₁ : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    rw [equilibratePair_mult_other L b₁ b₂ c h₁ h₂ hc₁ hc₂]
  rw [hm₁, hm₂, hrest]
  have := Jcost_geom_mean_lt (L.mult_pos h₁) (L.mult_pos h₂) hmult
  linarith

/-- Two agents, two directed bonds: `0 : 0→1` at multiplier `x`,
`1 : 1→0` at multiplier `y`. -/
def reciprocalPair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : BondLedger where
  bonds := {0, 1}
  mult := fun b => if b = 0 then x else y
  src := fun b => if b = 0 then 0 else 1
  dst := fun b => if b = 0 then 1 else 0
  mult_pos := by
    intro b hb
    by_cases hb0 : b = 0
    · simpa [hb0] using hx
    · simpa [hb0] using hy

theorem reciprocalPair_pairSkew (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (reciprocalPair x y hx hy).pairSkew 0 1 = Real.log x - Real.log y := by
  unfold pairSkew logFlow reciprocalPair
  norm_num [Finset.filter_insert, Finset.filter_singleton]

/-- The reciprocal pair is unbalanced in the directed sense whenever
`x ≠ y`: agent 0's books against agent 1 do not close. -/
theorem reciprocalPair_skew_ne_zero (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    (reciprocalPair x y hx hy).pairSkew 0 1 ≠ 0 := by
  rw [reciprocalPair_pairSkew]
  intro h0
  exact hne (Real.log_injOn_pos (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)
    (by linarith [sub_eq_zero.mp h0]))

private lemma reciprocalPair_mem₀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (0 : BondId) ∈ (reciprocalPair x y hx hy).bonds := by
  simp [reciprocalPair]

private lemma reciprocalPair_mem₁ (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1 : BondId) ∈ (reciprocalPair x y hx hy).bonds := by
  simp [reciprocalPair]

/-- Love applied to the reciprocal pair. -/
def lovedPair (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : BondLedger :=
  (reciprocalPair x y hx hy).equilibratePair 0 1
    (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)

/-- **After Love the pairwise skew is zero**: both directed bonds carry the
geometric mean, so the agents' mutual books close. -/
theorem lovedPair_pairSkew_zero (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (lovedPair x y hx hy).pairSkew 0 1 = 0 := by
  have hmult := equilibratePair_mult (reciprocalPair x y hx hy) 0 1
    (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)
    (by norm_num)
  unfold lovedPair at *
  unfold pairSkew logFlow
  rw [equilibratePair_bonds]
  have hfilter₀₁ :
      ((reciprocalPair x y hx hy).bonds.filter
        (fun b => ((reciprocalPair x y hx hy).equilibratePair 0 1
            (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)).src b = 0 ∧
          ((reciprocalPair x y hx hy).equilibratePair 0 1
            (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)).dst b = 1)) =
        {0} := by
    show ((reciprocalPair x y hx hy).bonds.filter
      (fun b => (reciprocalPair x y hx hy).src b = 0 ∧
        (reciprocalPair x y hx hy).dst b = 1)) = {0}
    unfold reciprocalPair
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have hfilter₁₀ :
      ((reciprocalPair x y hx hy).bonds.filter
        (fun b => ((reciprocalPair x y hx hy).equilibratePair 0 1
            (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)).src b = 1 ∧
          ((reciprocalPair x y hx hy).equilibratePair 0 1
            (reciprocalPair_mem₀ x y hx hy) (reciprocalPair_mem₁ x y hx hy)).dst b = 0)) =
        {1} := by
    show ((reciprocalPair x y hx hy).bonds.filter
      (fun b => (reciprocalPair x y hx hy).src b = 1 ∧
        (reciprocalPair x y hx hy).dst b = 0)) = {1}
    unfold reciprocalPair
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  rw [hfilter₀₁, hfilter₁₀, Finset.sum_singleton, Finset.sum_singleton,
      hmult.1, hmult.2, sub_self]

/-- Unequal inputs give a strict decrease in cost. -/
theorem lovedPair_cost_lt (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    (lovedPair x y hx hy).cost < (reciprocalPair x y hx hy).cost := by
  refine equilibratePair_strictly_lowers_cost _ 0 1 _ _ (by norm_num) ?_
  show (if (0 : BondId) = 0 then x else y) ≠ (if (1 : BondId) = 0 then x else y)
  simpa using hne

/-- **Love changes the pairwise σ of any unequilibrated reciprocal pair**:
before Love the skew is `ln x − ln y ≠ 0`; after Love it is `0`. Total
log-flow is conserved throughout
(`equilibratePair_conserves_logflow`). -/
theorem love_changes_pair_skew (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    (lovedPair x y hx hy).pairSkew 0 1 ≠
      (reciprocalPair x y hx hy).pairSkew 0 1 := by
  rw [lovedPair_pairSkew_zero]
  exact fun h => reciprocalPair_skew_ne_zero x y hx hy hne h.symm

end BondLedger
end
end BondConservation

/-! ## An agent's view of the same ledger -/

open BondConservation

noncomputable def netLogFlow (L : BondLedger) (i : AgentId) : ℝ :=
  (L.bonds.filter (fun b => L.src b = i)).sum (fun b => L.logFlow b) -
    (L.bonds.filter (fun b => L.dst b = i)).sum (fun b => L.logFlow b)

/-- On a balanced ledger every agent's net log-flow vanishes. -/
theorem netLogFlow_eq_zero_of_balanced (L : BondLedger) (h : L.Balanced)
    (i : AgentId) : netLogFlow L i = 0 := by
  unfold netLogFlow
  have hzero : ∀ (P : BondId → Prop) [DecidablePred P],
      (L.bonds.filter (fun b => P b)).sum (fun b => L.logFlow b) = 0 := by
    intro P _
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbm := Finset.mem_filter.mp hb
    unfold BondLedger.logFlow
    rw [h b hbm.1]
    simp
  rw [hzero, hzero]
  ring

/-- An agent, its ledger, the time and a positive capacity budget. -/
structure MoralState where
  /-- The underlying bond ledger (finite directed bonds, positive
      multipliers). -/
  ledger : BondLedger
  /-- The agent whose projection this state is. -/
  agent : AgentId
  /-- Tick coordinate (the ledger carrier has no clock of its own). -/
  tick : ℕ
  /-- Recognition-cost capacity available for transformations. -/
  energy : ℝ
  /-- Physical viability: positive available energy. -/
  energy_pos : 0 < energy

namespace MoralState

/-- Time coordinate of a moral state. -/
def time (s : MoralState) : ℕ := s.tick

noncomputable def skew (s : MoralState) : ℝ :=
  netLogFlow s.ledger s.agent

/-- Bonds incident to this agent on the ledger. -/
def agent_bonds (s : MoralState) : Finset BondId :=
  s.ledger.incidentBonds s.agent

/-- The agent's current J-burden: recognition cost summed over incident
    bonds. Distinct from `energy`, which is the available budget. -/
noncomputable def cost (s : MoralState) : ℝ :=
  s.ledger.agentCost s.agent

def Admissible (s : MoralState) : Prop := s.skew = 0

/-- A state over a balanced ledger is admissible. -/
theorem admissible_of_balanced (s : MoralState) (h : s.ledger.Balanced) :
    Admissible s :=
  netLogFlow_eq_zero_of_balanced s.ledger h s.agent

end MoralState

namespace Harm
open Cost

/-- Bond-level log-strain update. -/
structure ActionSpec where
  agent : AgentId
  support : Finset BondId
  logStrain : BondId → ℝ
  logStrain_zero_of_not_mem : ∀ {b}, b ∉ support → logStrain b = 0

/-- Scaling factor induced by log-strain: x' = x * exp(v). -/
noncomputable def ActionSpec.factor (action : ActionSpec) (b : BondId) : ℝ :=
  Real.exp (action.logStrain b)

/-- Total log-strain applied by an action (sum over support). -/
noncomputable def ActionSpec.totalLogStrain (action : ActionSpec) : ℝ :=
  action.support.sum action.logStrain

def ActionSpec.sigmaBalanced (action : ActionSpec) : Prop :=
  action.totalLogStrain = 0

/-- **The real update**: apply an action to a bond ledger by scaling each
bond's multiplier by `exp (logStrain b)`. Off the support the strain is zero,
so the factor is 1 and the bond is untouched. Topology and endpoints are
preserved. -/
noncomputable def applyAction (action : ActionSpec) (L : BondLedger) :
    BondLedger where
  bonds := L.bonds
  mult := fun b => L.mult b * Real.exp (action.logStrain b)
  src := L.src
  dst := L.dst
  mult_pos := fun hb => mul_pos (L.mult_pos hb) (Real.exp_pos _)

@[simp] theorem applyAction_bonds (action : ActionSpec) (L : BondLedger) :
    (applyAction action L).bonds = L.bonds := rfl

@[simp] theorem applyAction_mult (action : ActionSpec) (L : BondLedger)
    (b : BondId) :
    (applyAction action L).mult b = L.mult b * Real.exp (action.logStrain b) :=
  rfl

/-- Actions preserve incidence: they strain bonds, they do not rewire them. -/
theorem applyAction_incidentBonds (action : ActionSpec) (L : BondLedger)
    (k : AgentId) :
    (applyAction action L).incidentBonds k = L.incidentBonds k := rfl

/-- **Harm** of action (by agent `i`) on agent `j`, against a baseline
ledger: the change in `j`'s local J-burden. -/
noncomputable def harm (i j : AgentId) (action : ActionSpec)
    (baseline : BondLedger) (_h_agent : action.agent = i) : ℝ :=
  (applyAction action baseline).agentCost j - baseline.agentCost j

/-- On a balanced baseline every incident cost starts at zero. -/
theorem harm_nonneg (i j : AgentId) (action : ActionSpec)
    (baseline : BondLedger) (h_agent : action.agent = i)
    (h_balanced : baseline.Balanced) :
    0 ≤ harm i j action baseline h_agent := by
  unfold harm
  rw [sub_nonneg]
  unfold BondLedger.agentCost
  rw [applyAction_incidentBonds]
  refine Finset.sum_le_sum ?_
  intro b hb
  have hbm : b ∈ baseline.bonds := (Finset.mem_filter.mp hb).1
  rw [applyAction_mult, h_balanced b hbm, one_mul]
  calc Jcost 1 = 0 := Jcost_unit0
    _ ≤ Jcost (Real.exp (action.logStrain b)) :=
        Jcost_nonneg (Real.exp_pos _)

/-- An action is "internalized" for an agent if its support avoids every bond
incident to that agent. -/
def InternalizedFor (action : ActionSpec) (i : AgentId) (L : BondLedger) :
    Prop :=
  ∀ b ∈ action.support, b ∉ L.incidentBonds i

/-- **Internalized actions incur no self-harm**: every bond incident to the
agent lies off the support, carries zero strain, and is untouched. -/
theorem harm_self_zero_of_internalized (i : AgentId) (action : ActionSpec)
    (baseline : BondLedger) (h_agent : action.agent = i)
    (h_int : InternalizedFor action i baseline) :
    harm i i action baseline h_agent = 0 := by
  unfold harm
  rw [sub_eq_zero]
  unfold BondLedger.agentCost
  rw [applyAction_incidentBonds]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hnot : b ∉ action.support := fun hmem => h_int b hmem hb
  rw [applyAction_mult, action.logStrain_zero_of_not_mem hnot,
      Real.exp_zero, mul_one]

/-- The neutral action strains nothing. -/
noncomputable def neutral_action (i : AgentId) : ActionSpec where
  agent := i
  support := ∅
  logStrain := fun _ => 0
  logStrain_zero_of_not_mem := fun _ => rfl

/-- The neutral action imposes zero harm on every agent, against every
baseline. -/
theorem neutral_action_harm_zero (i j : AgentId) (baseline : BondLedger) :
    harm i j (neutral_action i) baseline rfl = 0 := by
  unfold harm
  rw [sub_eq_zero]
  unfold BondLedger.agentCost
  rw [applyAction_incidentBonds]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [applyAction_mult]
  show Jcost (baseline.mult b * Real.exp 0) = Jcost (baseline.mult b)
  rw [Real.exp_zero, mul_one]

/-- An action of total strain zero preserves total log flow when all of
its support is active. The support restriction prevents an inactive offset. -/
theorem conserved_logFlow (a : ActionSpec) (L : BondLedger)
    (hs : a.support ⊆ L.bonds) (h : a.sigmaBalanced) :
    (∑ b ∈ L.bonds, (applyAction a L).logFlow b) = ∑ b ∈ L.bonds, L.logFlow b := by
  have hz : (∑ b ∈ L.bonds, a.logStrain b) = 0 := by
    rw [← Finset.sum_subset hs (fun b _ hb => a.logStrain_zero_of_not_mem hb)]
    exact h
  calc
    _ = ∑ b ∈ L.bonds, (L.logFlow b + a.logStrain b) := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      unfold BondLedger.logFlow
      rw [applyAction_mult, Real.log_mul (L.mult_pos hb).ne' (Real.exp_pos _).ne', Real.log_exp]
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

/-- Repair a single active bond by undoing its log flow. -/
noncomputable def repair : ActionSpec where
  agent := 0
  support := {0}
  logStrain := fun b => if b = 0 then -Real.log 2 else 0
  logStrain_zero_of_not_mem := by
    intro b hb
    have : b ≠ 0 := by simpa using hb
    simp [this]

/-- A bond of multiplier two can be restored to one, reducing incident cost.
This single-bond repair is distinct from product-conserving pair repair. -/
theorem exists_negative_harm_off_balance :
    ∃ (i j : AgentId) (action : ActionSpec) (baseline : BondLedger)
      (h : action.agent = i), harm i j action baseline h < 0 := by
  let L : BondLedger := {
    bonds := {0}
    mult := fun _ => 2
    src := fun _ => 0
    dst := fun _ => 1
    mult_pos := fun _ => by norm_num
  }
  refine ⟨0, 0, repair, L, rfl, ?_⟩
  have hi : L.incidentBonds 0 = {0} := by simp [BondLedger.incidentBonds, L]
  unfold harm BondLedger.agentCost
  rw [applyAction_incidentBonds, hi, Finset.sum_singleton, Finset.sum_singleton, applyAction_mult]
  change Jcost (2 * Real.exp (-Real.log 2)) - Jcost 2 < 0
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num [Jcost]

end Harm

namespace Consent

open BondConservation Harm

noncomputable def agentLocalValue (L : BondLedger) (i : BondConservation.AgentId) : ℝ :=
  - L.agentCost i

def LedgerConsent (action : ActionSpec) (L : BondLedger) (i : BondConservation.AgentId) : Prop :=
  agentLocalValue (applyAction action L) i ≥ agentLocalValue L i

theorem ledgerConsent_iff_harm_nonpos (action : ActionSpec) (L : BondLedger)
    (i : BondConservation.AgentId) :
    LedgerConsent action L i ↔
      harm action.agent i action L rfl ≤ 0 := by
  unfold LedgerConsent agentLocalValue harm
  constructor
  · intro h; linarith
  · intro h; linarith

theorem ledgerConsent_of_internalized (action : ActionSpec) (L : BondLedger)
    (i : BondConservation.AgentId) (h_int : ∀ b ∈ action.support, b ∉ L.incidentBonds i) :
    LedgerConsent action L i := by
  unfold LedgerConsent agentLocalValue
  have hcost : (applyAction action L).agentCost i = L.agentCost i := by
    unfold BondLedger.agentCost
    rw [applyAction_incidentBonds]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hnot : b ∉ action.support := fun hmem => h_int b hmem hb
    rw [applyAction_mult, action.logStrain_zero_of_not_mem hnot,
        Real.exp_zero, mul_one]
  rw [hcost]

theorem ledgerConsent_neutral (i j : BondConservation.AgentId) (L : BondLedger) :
    LedgerConsent (neutral_action j) L i :=
  ledgerConsent_of_internalized _ L i (by intro b hb; simp [neutral_action] at hb)

theorem ledgerConsent_iff_harm_zero_of_balanced (action : ActionSpec)
    (L : BondLedger) (i : BondConservation.AgentId) (h_bal : L.Balanced) :
    LedgerConsent action L i ↔
      harm action.agent i action L rfl = 0 := by
  rw [ledgerConsent_iff_harm_nonpos]
  constructor
  · intro hle
    exact le_antisymm hle (harm_nonneg action.agent i action L rfl h_bal)
  · intro heq
    exact le_of_eq heq

theorem ledgerConsent_depends_on_agent :
    ∃ (action : ActionSpec) (L : BondLedger) (i j : BondConservation.AgentId),
      LedgerConsent action L i ∧ ¬ LedgerConsent action L j := by
  classical
  -- Baseline: one bond 0 : agent 0 → agent 1 at multiplier 1 (balanced).
  refine ⟨{ agent := 0, support := {0},
            logStrain := fun b => if b = 0 then 1 else 0,
            logStrain_zero_of_not_mem := by
              intro b hb
              have : b ≠ 0 := by simpa using hb
              simp [this] },
          { bonds := {0}, mult := fun _ => 1,
            src := fun _ => 0, dst := fun _ => 1,
            mult_pos := fun _ => one_pos },
          2, 0, ?_, ?_⟩
  · -- Agent 2 has no incident bonds: the local cost test passes.
    apply ledgerConsent_of_internalized
    intro b hb
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    unfold BondLedger.incidentBonds
    simp
  · -- Agent 0 is incident to the strained bond: J-burden rises from 0 to
    -- J(e) > 0, so the local cost test fails.
    have hcost_before :
        BondLedger.agentCost
          { bonds := {0}, mult := fun _ => 1,
            src := fun _ => 0, dst := fun _ => 1,
            mult_pos := fun _ => one_pos } 0 = 0 := by
      unfold BondLedger.agentCost BondLedger.incidentBonds
      simp [Cost.Jcost_unit0]
    have hJe : 0 < Cost.Jcost (Real.exp 1) := by
      apply Cost.Jcost_pos_of_ne_one _ (Real.exp_pos 1)
      intro h1
      have := Real.exp_one_gt_d9
      rw [h1] at this
      norm_num at this
    have hcost_after :
        BondLedger.agentCost
          (applyAction
            { agent := 0, support := {0},
              logStrain := fun b => if b = 0 then 1 else 0,
              logStrain_zero_of_not_mem := by
                intro b hb
                have : b ≠ 0 := by simpa using hb
                simp [this] }
            { bonds := {0}, mult := fun _ => 1,
              src := fun _ => 0, dst := fun _ => 1,
              mult_pos := fun _ => one_pos }) 0 = Cost.Jcost (Real.exp 1) := by
      unfold BondLedger.agentCost
      rw [applyAction_incidentBonds]
      unfold BondLedger.incidentBonds
      simp [applyAction_mult]
    intro hcon
    unfold LedgerConsent agentLocalValue at hcon
    rw [hcost_before, hcost_after] at hcon
    -- hcon : -(J (exp 1)) ≥ -0, contradicting 0 < J (exp 1)
    have : Cost.Jcost (Real.exp 1) ≤ 0 := by linarith
    linarith

/-- Each act identifies its authors, including its initiating agent. -/
structure AuthoredAct where
  action : ActionSpec
  authors : Finset AgentId
  initiator : action.agent ∈ authors

/-- The authorship convention. No inference about coercion is made here. -/
def Consents (act : AuthoredAct) (i : AgentId) : Prop := i ∈ act.authors

/-- Even a harmless change supplies no evidence that a bystander wrote it. -/
theorem nonworsening_without_authorship (L : BondLedger) :
    ∃ act : AuthoredAct, LedgerConsent act.action L 1 ∧ ¬ Consents act 1 := by
  refine ⟨⟨neutral_action 0, {0}, by simp [neutral_action]⟩, ledgerConsent_neutral 1 0 L, ?_⟩
  simp [Consents]

/-- An author may accept a personal cost. -/
theorem authorship_without_nonworsening :
    ∃ (act : AuthoredAct) (L : BondLedger) (i : AgentId),
      Consents act i ∧ ¬ LedgerConsent act.action L i := by
  obtain ⟨a, L, _, i, _, h⟩ := ledgerConsent_depends_on_agent
  exact ⟨⟨a, {a.agent, i}, by simp⟩, L, i, by simp [Consents], h⟩

end Consent
end RecognitionPhysics.Ethics
