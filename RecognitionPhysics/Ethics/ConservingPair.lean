import RecognitionPhysics.Ethics.Effects

/-! # A conserving repair on the directed bond ledger

Two active bonds receive equal and opposite log strains. The optimizing action
equalizes their multipliers while leaving every other entry unchanged. Its
effect on the whole ledger and on individual projections is computed below.
-/

namespace RecognitionPhysics.Ethics.ConservingPair

open Cost BondConservation BondLedger Harm
noncomputable section

def meanLog (x y : ℝ) : ℝ := (Real.log x + Real.log y) / 2

def halfSkew (x y : ℝ) : ℝ := (Real.log x - Real.log y) / 2

def residual (x y : ℝ) : ℝ := 2 * (Real.cosh (meanLog x y) - 1)

def removable (x y : ℝ) : ℝ :=
  2 * Real.cosh (meanLog x y) * (Real.cosh (halfSkew x y) - 1)

theorem log_coordinates (m d : ℝ) :
    Jcost (Real.exp (m+d)) + Jcost (Real.exp (m-d)) =
      2 * Real.cosh m * Real.cosh d - 2 := by
  have h : ∀ t, Jcost (Real.exp t) = Real.cosh t - 1 := by
    intro t
    rw [Jcost, Real.cosh_eq, Real.exp_neg]
  rw [h, h, Real.cosh_add, Real.cosh_sub]
  ring

theorem split_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Jcost x + Jcost y = residual x y + removable x y := by
  have he := log_coordinates (meanLog x y) (halfSkew x y)
  rw [show meanLog x y + halfSkew x y = Real.log x by unfold meanLog halfSkew; ring,
    show meanLog x y - halfSkew x y = Real.log y by unfold meanLog halfSkew; ring,
    Real.exp_log hx, Real.exp_log hy] at he
  rw [he, residual, removable]
  ring

theorem residual_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    residual x y = 2 * Jcost (Real.sqrt (x*y)) := by
  have he : meanLog x y = Real.log (Real.sqrt (x*y)) := by
    unfold meanLog
    linarith [geom_mean_conserves_logflow hx hy]
  have hp := sqrt_mul_pos hx hy
  rw [residual, he, Real.cosh_eq, Real.exp_neg, Real.exp_log hp, Jcost]

theorem residual_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    residual x y = 0 ↔ x*y = 1 := by
  rw [residual_eq hx hy, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Jcost_eq_zero_iff _ (sqrt_mul_pos hx hy)]
  constructor
  · intro h
    rw [← Real.sq_sqrt (mul_pos hx hy).le, h, one_pow]
  intro h
  rw [h, Real.sqrt_one]

theorem residual_fixed {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hp : u*v = x*y) : residual u v = residual x y := by
  rw [residual_eq hx hy, residual_eq hu hv, hp]

theorem fixed_product {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hp : u*v = x*y) :
    residual x y ≤ Jcost u + Jcost v ∧
    (Jcost u + Jcost v = residual x y ↔ u = Real.sqrt (x*y) ∧ v = Real.sqrt (x*y)) := by
  obtain ⟨le, eq⟩ := geom_mean_unique_min_of_product hx hy hu hv hp
  rw [residual_eq hx hy]
  refine ⟨le, ?_⟩
  constructor
  · intro h
    have he := eq h
    have hg : Real.sqrt (x*y) = u := by rw [← hp, ← he, ← pow_two, Real.sqrt_sq hu.le]
    exact ⟨hg.symm, he.symm.trans hg.symm⟩
  rintro ⟨h1, h2⟩
  rw [h1, h2, two_mul]

theorem removable_sign {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ removable x y ∧ (0 < removable x y ↔ x ≠ y) := by
  have h := split_cost hx hy
  have he := (fixed_product hx hy hx hy rfl)
  refine ⟨by linarith [he.1], ?_⟩
  constructor
  · intro hp eq
    have hg : Real.sqrt (x*y) = x := by rw [← eq, ← pow_two, Real.sqrt_sq hx.le]
    have hm := he.2.mpr ⟨hg.symm, eq.symm.trans hg.symm⟩
    linarith
  intro hn
  rw [residual_eq hx hy] at h
  linarith [Jcost_geom_mean_lt hx hy hn]

/-- The actor label identifies the action in the harm readout. It confers no
authority. The support consists of the two selected bond identifiers. -/
def action (actor : AgentId) (L : BondLedger) (a b : BondId) : ActionSpec where
  agent := actor
  support := {a,b}
  logStrain c :=
    if c = a then -halfSkew (L.mult a) (L.mult b)
    else if c = b then halfSkew (L.mult a) (L.mult b) else 0
  logStrain_zero_of_not_mem := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [hc.1, hc.2]

theorem balanced_action (actor : AgentId) (L : BondLedger) {a b : BondId} (hab : a ≠ b) :
    (action actor L a b).sigmaBalanced := by
  simp [ActionSpec.sigmaBalanced, ActionSpec.totalLogStrain, action, hab, hab.symm]

theorem realizes (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b) :
    applyAction (action actor L a b) L = L.equilibratePair a b ha hb := by
  have hx := L.mult_pos ha
  have hy := L.mult_pos hb
  have hg := geom_mean_conserves_logflow hx hy
  have hp := sqrt_mul_pos hx hy
  obtain ⟨eq1,eq2⟩ := L.equilibratePair_mult a b ha hb hab
  refine Effects.ledger_ext rfl ?_ rfl rfl
  funext c
  rw [applyAction_mult]
  by_cases hc : c = a
  · subst c
    rw [eq1]
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hx (Real.exp_pos _))) (Set.mem_Ioi.mpr hp)
    rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    simp only [action, if_true, halfSkew]
    linarith
  by_cases hd : c = b
  · subst c
    rw [eq2]
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hy (Real.exp_pos _))) (Set.mem_Ioi.mpr hp)
    rw [Real.log_mul (ne_of_gt hy) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    simp only [action, if_neg hab.symm, if_true, halfSkew]
    linarith
  rw [L.equilibratePair_mult_other a b c ha hb hc hd]
  simp [action, hc, hd]

theorem pair_conservation (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b) :
    let M := applyAction (action actor L a b) L
    M.mult a * M.mult b = L.mult a * L.mult b ∧
    M.logFlow a + M.logFlow b = L.logFlow a + L.logFlow b ∧ M.logFlow a - M.logFlow b = 0 := by
  dsimp only
  rw [realizes actor L ha hb hab]
  refine ⟨?_, L.equilibratePair_conserves_logflow a b ha hb hab,
    L.equilibrate_pair_equalizes_log_flows a b ha hb hab⟩
  obtain ⟨ea,eb⟩ := L.equilibratePair_mult a b ha hb hab
  rw [ea, eb, ← pow_two, Real.sq_sqrt (mul_pos (L.mult_pos ha) (L.mult_pos hb)).le]

theorem total_flow (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b) :
    (∑ c ∈ L.bonds, (applyAction (action actor L a b) L).logFlow c) =
      ∑ c ∈ L.bonds, L.logFlow c := by
  apply conserved_logFlow _ _ _ (balanced_action actor L hab)
  intro c hc
  change c ∈ ({a,b} : Finset BondId) at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> assumption

theorem total_cost (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b) :
    (applyAction (action actor L a b) L).cost - L.cost = -removable (L.mult a) (L.mult b) := by
  rw [realizes actor L ha hb hab, L.equilibratePair_cost a b ha hb hab,
    L.cost_pair_decomposition a b ha hb hab, split_cost (L.mult_pos ha) (L.mult_pos hb),
    residual_eq (L.mult_pos ha) (L.mult_pos hb)]
  ring

/-- Extract the two contributions in any selected set of bonds. -/
theorem sum_change (s : Finset BondId) (f g : BondId → ℝ) {a b : BondId}
    (hab : a ≠ b) (same : ∀ c, c ≠ a → c ≠ b → f c = g c) :
    s.sum f - s.sum g =
      (if a ∈ s then f a - g a else 0) + (if b ∈ s then f b - g b else 0) := by
  have eq : (fun c => f c - g c) = fun c =>
      (if c = a then f a - g a else 0) + (if c = b then f b - g b else 0) := by
    funext c
    by_cases h : c = a
    · subst c; simp [hab]
    by_cases k : c = b
    · subst c; simp [hab.symm]
    simp [h, k, same c h k]
  rw [← Finset.sum_sub_distrib, eq, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']

/-- The least-cost resulting ledger is unique among actions with support
contained in this pair and zero total strain. Actor labels remain free. -/
theorem unique_outcome (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b)
    (A : ActionSpec) (hs : A.support ⊆ {a,b}) (hz : A.sigmaBalanced) :
    (applyAction (action actor L a b) L).cost ≤ (applyAction A L).cost ∧
      ((applyAction A L).cost = (applyAction (action actor L a b) L).cost ↔
        applyAction A L = applyAction (action actor L a b) L) := by
  have hz2 : A.logStrain a + A.logStrain b = 0 := by
    have h : (∑ c ∈ ({a,b} : Finset BondId), A.logStrain c) = 0 := by
      rw [← Finset.sum_subset hs (fun c _ hc => A.logStrain_zero_of_not_mem hc)]
      exact hz
    simpa [hab] using h
  have hp : (applyAction A L).mult a * (applyAction A L).mult b = L.mult a * L.mult b := by
    rw [applyAction_mult, applyAction_mult, mul_mul_mul_comm, ← Real.exp_add, hz2,
      Real.exp_zero, mul_one]
  have same : ∀ c, c ≠ a → c ≠ b → (applyAction A L).mult c = L.mult c := by
    intro c hca hcb
    have hn : c ∉ A.support := fun hc => (by simp [hca,hcb] : c ∉ ({a,b} : Finset BondId)) (hs hc)
    rw [applyAction_mult, A.logStrain_zero_of_not_mem hn, Real.exp_zero, mul_one]
  have h := fixed_product (L.mult_pos ha) (L.mult_pos hb)
    ((applyAction A L).mult_pos ha) ((applyAction A L).mult_pos hb) hp
  have ht := total_cost actor L ha hb hab
  have hl := split_cost (L.mult_pos ha) (L.mult_pos hb)
  have hd : (applyAction A L).cost - L.cost =
      (Jcost ((applyAction A L).mult a) - Jcost (L.mult a)) +
      (Jcost ((applyAction A L).mult b) - Jcost (L.mult b)) := by
    unfold cost
    rw [applyAction_bonds, sum_change _ _ _ hab
      (fun c hca hcb => congrArg Jcost (same c hca hcb)), if_pos ha, if_pos hb]
  refine ⟨by linarith [h.1], ?_⟩
  constructor
  · intro he
    obtain ⟨e,f⟩ := h.2.mp (by linarith)
    rw [realizes actor L ha hb hab]
    obtain ⟨ea,eb⟩ := L.equilibratePair_mult a b ha hb hab
    refine Effects.ledger_ext rfl ?_ rfl rfl
    funext c
    by_cases hca : c = a
    · subst c; exact e.trans ea.symm
    by_cases hcb : c = b
    · subst c; exact f.trans eb.symm
    exact (same c hca hcb).trans (L.equilibratePair_mult_other a b c ha hb hca hcb).symm
  exact fun he => congrArg BondLedger.cost he

/-- This pair joins distinct participants in opposite directions. Other bonds
between them and with third parties are unrestricted. -/
def Opposite (L : BondLedger) (a b : BondId) (i j : AgentId) : Prop :=
  a ∈ L.bonds ∧ b ∈ L.bonds ∧ i ≠ j ∧ L.src a = i ∧ L.dst a = j ∧ L.src b = j ∧ L.dst b = i

theorem distinct {L : BondLedger} {a b : BondId} {i j : AgentId}
    (h : Opposite L a b i j) : a ≠ b := by
  obtain ⟨_,_,hij,hsa,_,hsb,_⟩ := h
  intro he
  exact hij (hsa.symm.trans ((congrArg L.src he).trans hsb))

theorem participant_change (actor k : AgentId) {L : BondLedger} {a b : BondId} {i j : AgentId}
    (h : Opposite L a b i j) :
    harm actor k (action actor L a b) L rfl =
      if k = i ∨ k = j then -removable (L.mult a) (L.mult b) else 0 := by
  have hab := distinct h
  obtain ⟨ha,hb,_,hsa,hda,hsb,hdb⟩ := h
  obtain ⟨ea,eb⟩ := L.equilibratePair_mult a b ha hb hab
  have h1 : a ∈ L.incidentBonds k ↔ k = i ∨ k = j := by
    simp [incidentBonds,ha,hsa,hda,eq_comm]
  have h2 : b ∈ L.incidentBonds k ↔ k = i ∨ k = j := by
    simp [incidentBonds,hb,hsb,hdb,eq_comm,or_comm]
  unfold harm
  rw [realizes actor L ha hb hab]
  unfold agentCost
  rw [equilibratePair_incidentBonds, sum_change _ _ _ hab (fun c hca hcb =>
    congrArg Jcost (L.equilibratePair_mult_other a b c ha hb hca hcb)), ea, eb]
  by_cases hk : k = i ∨ k = j
  · rw [if_pos (h1.mpr hk), if_pos (h2.mpr hk), if_pos hk]
    linarith [split_cost (L.mult_pos ha) (L.mult_pos hb), residual_eq (L.mult_pos ha) (L.mult_pos hb)]
  rw [if_neg (mt h1.mp hk), if_neg (mt h2.mp hk), if_neg hk, zero_add]

/-- Change in the log flow of an arbitrary collection of bonds. -/
theorem flow_change (actor : AgentId) (L : BondLedger) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (hab : a ≠ b) (s : Finset BondId) :
    (∑ c ∈ s, (applyAction (action actor L a b) L).logFlow c) - (∑ c ∈ s, L.logFlow c) =
      (if a ∈ s then -halfSkew (L.mult a) (L.mult b) else 0) +
      (if b ∈ s then halfSkew (L.mult a) (L.mult b) else 0) := by
  have eq : ∀ c ∈ L.bonds, (applyAction (action actor L a b) L).logFlow c - L.logFlow c =
      (action actor L a b).logStrain c := by
    intro c hc
    rw [logFlow, logFlow, applyAction_mult, Real.log_mul (ne_of_gt (L.mult_pos hc))
      (ne_of_gt (Real.exp_pos _)), Real.log_exp, add_sub_cancel_left]
  rw [sum_change _ _ _ hab (by
    intro c hca hcb
    simp [logFlow, action, hca, hcb]), eq a ha, eq b hb]
  simp [action, hab.symm]

/-- The difference of the two selected flows disappears. Any other parallel
bonds contribute their original skew. -/
theorem pair_skew (actor : AgentId) {L : BondLedger} {a b : BondId} {i j : AgentId}
    (h : Opposite L a b i j) :
    (applyAction (action actor L a b) L).pairSkew i j =
      L.pairSkew i j - 2 * halfSkew (L.mult a) (L.mult b) := by
  have hab := distinct h
  obtain ⟨ha,hb,hij,hsa,hda,hsb,hdb⟩ := h
  have f := flow_change actor L ha hb hab (L.bonds.filter (fun c => L.src c = i ∧ L.dst c = j))
  have g := flow_change actor L ha hb hab (L.bonds.filter (fun c => L.src c = j ∧ L.dst c = i))
  simp [ha,hb,hsa,hda,hsb,hdb,hij,hij.symm] at f g
  unfold pairSkew
  simp only [applyAction_bonds, show (applyAction (action actor L a b) L).src = L.src from rfl,
    show (applyAction (action actor L a b) L).dst = L.dst from rfl]
  linarith

theorem net_change (actor k : AgentId) {L : BondLedger} {a b : BondId} {i j : AgentId}
    (h : Opposite L a b i j) :
    netLogFlow (applyAction (action actor L a b) L) k - netLogFlow L k =
      (if k = i then -2 * halfSkew (L.mult a) (L.mult b) else 0) +
      (if k = j then 2 * halfSkew (L.mult a) (L.mult b) else 0) := by
  have hab := distinct h
  obtain ⟨ha,hb,_,hsa,hda,hsb,hdb⟩ := h
  have f := flow_change actor L ha hb hab (L.bonds.filter (fun c => L.src c = k))
  have g := flow_change actor L ha hb hab (L.bonds.filter (fun c => L.dst c = k))
  simp only [Finset.mem_filter, ha,hb,hsa,hda,hsb,hdb,true_and,eq_comm (a := i) (b := k),
    eq_comm (a := j) (b := k)] at f g
  unfold netLogFlow
  simp only [applyAction_bonds, show (applyAction (action actor L a b) L).src = L.src from rfl,
    show (applyAction (action actor L a b) L).dst = L.dst from rfl]
  split_ifs at f g ⊢ <;> linarith

/-- Compare projections with the agent, tick and available capacity fixed. -/
theorem projection (actor : AgentId) (s : MoralState) {a b : BondId} {i j : AgentId}
    (h : Opposite s.ledger a b i j) :
    let t := {s with ledger := applyAction (action actor s.ledger a b) s.ledger}
    let x := s.ledger.mult a
    let y := s.ledger.mult b
    t.cost - s.cost = (if s.agent = i ∨ s.agent = j then -removable x y else 0) ∧
    t.skew - s.skew = (if s.agent = i then -2 * halfSkew x y else 0) +
      (if s.agent = j then 2 * halfSkew x y else 0) :=
  ⟨participant_change actor s.agent h, net_change actor s.agent h⟩

/-- Removing all pair skew still leaves nonzero cost at product four. -/
theorem four_one :
    let L := reciprocalPair 4 1 (by norm_num) (by norm_num)
    let M := applyAction (action 0 L 0 1) L
    L.cost = 9/8 ∧ M.mult 0 = 2 ∧ M.mult 1 = 2 ∧ M.cost = 1/2 ∧
      M.pairSkew 0 1 = 0 ∧ ¬ M.Balanced ∧
      ∀ k, harm 0 k (action 0 L 0 1) L rfl = if k = 0 ∨ k = 1 then -(5/8) else 0 := by
  intro L M
  have ha : 0 ∈ L.bonds := by simp [L,reciprocalPair]
  have hb : 1 ∈ L.bonds := by simp [L,reciprocalPair]
  have hab : (0 : BondId) ≠ 1 := by decide
  have ho : Opposite L 0 1 0 1 := ⟨ha,hb,hab,rfl,rfl,rfl,rfl⟩
  have he : M = L.equilibratePair 0 1 ha hb := realizes 0 L ha hb hab
  have hs : Real.sqrt (L.mult 0 * L.mult 1) = 2 := by
    change Real.sqrt ((4 : ℝ) * 1) = 2
    rw [show (4 : ℝ) * 1 = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨ea,eb⟩ := L.equilibratePair_mult 0 1 ha hb hab
  have h0 : M.mult 0 = 2 := by rw [he,ea,hs]
  have h1 : M.mult 1 = 2 := by rw [he,eb,hs]
  have hl : L.cost = 9/8 := by norm_num [cost,L,reciprocalPair,Jcost]
  have hm : M.cost = 1/2 := by
    unfold cost
    rw [show M.bonds = {0,1} from rfl, Finset.sum_insert (by simp), Finset.sum_singleton,h0,h1]
    norm_num [Jcost]
  refine ⟨hl,h0,h1,hm,?_,?_,?_⟩
  · rw [he]
    exact lovedPair_pairSkew_zero 4 1 (by norm_num) (by norm_num)
  · intro hbal
    exact (by norm_num : (2 : ℝ) ≠ 1) (h0.symm.trans (hbal 0 ha))
  intro k
  have dec : M.cost - L.cost = -removable (L.mult 0) (L.mult 1) := total_cost 0 L ha hb hab
  rw [participant_change 0 k ho, ← dec, hm, hl]
  norm_num

/-- A parallel reverse bond can cancel the original skew. Repairing only
the chosen pair then lowers cost and makes aggregate skew nonzero. -/
theorem parallel_bond :
    ∃ L : BondLedger, Opposite L 0 1 0 1 ∧ L.pairSkew 0 1 = 0 ∧
      (applyAction (action 0 L 0 1) L).cost < L.cost ∧
      (applyAction (action 0 L 0 1) L).pairSkew 0 1 < 0 := by
  let L : BondLedger :=
    { bonds := {0,1,2}
      mult := fun c => if c = 1 then 1 else 4
      src := fun c => if c = 0 then 0 else 1
      dst := fun c => if c = 0 then 1 else 0
      mult_pos := by intro c _; split <;> norm_num }
  have h : Opposite L 0 1 0 1 := by norm_num [Opposite,L]
  have hk : L.pairSkew 0 1 = 0 := by
    norm_num [pairSkew,logFlow,L,Finset.filter_insert,Finset.filter_singleton]
  refine ⟨L,h,hk,?_,?_⟩
  · rw [realizes 0 L h.1 h.2.1 (distinct h)]
    exact L.equilibratePair_strictly_lowers_cost 0 1 h.1 h.2.1 (distinct h) (by norm_num [L])
  rw [pair_skew 0 h,hk]
  change 0 - 2 * halfSkew 4 1 < 0
  unfold halfSkew
  rw [Real.log_one]
  linarith [Real.log_pos (by norm_num : 1 < (4 : ℝ))]

end
end RecognitionPhysics.Ethics.ConservingPair
