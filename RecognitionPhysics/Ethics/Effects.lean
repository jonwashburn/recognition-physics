import RecognitionPhysics.Ethics.Core

/-!
# Signed changes on a common bond ledger

A participant's cost sums the recognition costs of the active bonds incident
to that participant. Harm is the change in that sum. A shared bond can enter
the costs of both participants but enters the cost of the whole ledger once.

For a specified change to a single bond, a signed cost change determines its
positive multiplier at a known incident participant. Two consecutive changes
also distinguish incidence. Direction uses a separate signed flow reading.
These results assume the stated readings. They do not establish access,
physical feasibility, conservation or consent.

For a fixed finite economic chart and a supplied comparison profile, the
change of profile determines a strain on the same bonds. Applying this action
to the initial ledger gives the final ledger exactly. Which physical signals
give the actual and required quantities is a premise of that reading.
-/

namespace RecognitionPhysics.Ethics.Effects

set_option autoImplicit false

open Cost BondConservation Harm

noncomputable section

/-! ## What a calibrated change determines -/

/-- Signed cost increment for a calibrated multiplicative strain. -/
def response (r x : ℝ) : ℝ := Jcost (r * x) - Jcost x

theorem response_formula {r x : ℝ} (hr : r ≠ 0) (hx : x ≠ 0) :
    response r x = (r - 1) / 2 * (x - 1 / (r * x)) := by
  unfold response Jcost
  field_simp [hr, hx]
  ring

theorem response_difference {r x y : ℝ}
    (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    response r x - response r y =
      (r - 1) / 2 * (x - y) * (1 + 1 / (r * x * y)) := by
  rw [response_formula hr hx, response_formula hr hy]
  field_simp [hr, hx, hy]
  ring

theorem response_strictMono {r : ℝ} (hr : 1 < r) :
    StrictMonoOn (response r) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hfactor : 0 < 1 + 1 / (r * y * x) := by positivity
  have hdiff : 0 < response r y - response r x := by
    rw [response_difference hr0.ne' (ne_of_gt hy) (ne_of_gt hx)]
    exact mul_pos (mul_pos (div_pos (sub_pos.mpr hr) (by norm_num))
      (sub_pos.mpr hxy)) hfactor
  linarith

theorem response_injective {r x y : ℝ} (hr : 1 < r)
    (hx : 0 < x) (hy : 0 < y) (h : response r x = response r y) : x = y :=
  (response_strictMono hr).injOn hx hy h

/-- Two successive uses of the same calibrated actuator have a uniformly
positive difference. This is stronger than just having no common zero. -/
theorem successive_response_gap {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    2 * Jcost r ≤ response r (r * x) - response r x := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hid : response r (r * x) - response r x - 2 * Jcost r =
      (r - 1) ^ 2 * (r * x - 1) ^ 2 / (2 * r ^ 2 * x) := by
    unfold response Jcost
    field_simp [hr0.ne', hx.ne']
    ring
  have hnonneg : 0 ≤ (r - 1) ^ 2 * (r * x - 1) ^ 2 /
      (2 * r ^ 2 * x) := by positivity
  linarith

theorem successive_responses_not_both_zero {r x : ℝ}
    (hr : 1 < r) (hx : 0 < x) :
    ¬ (response r x = 0 ∧ response r (r * x) = 0) := by
  intro h
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hpos : 0 < Jcost r := by
    rw [Jcost_eq_sq hr0.ne']
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hr)) (by positivity)
  have := successive_response_gap hr hx
  rcases h with ⟨hfirst, hsecond⟩
  rw [hfirst, hsecond] at this
  linarith

/-- A literal singleton action. `r > 0` is imposed by the theorems using
its calibrated multiplicative interpretation. -/
def probe (actor : AgentId) (b : BondId) (r : ℝ) : ActionSpec where
  agent := actor
  support := {b}
  logStrain c := if c = b then Real.log r else 0
  logStrain_zero_of_not_mem := by
    intro c hc
    simp only [Finset.mem_singleton] at hc
    simp [hc]

theorem probe_mult (actor : AgentId) (b c : BondId) (r : ℝ)
    (hr : 0 < r) (L : BondLedger) :
    (applyAction (probe actor b r) L).mult c =
      if c = b then L.mult c * r else L.mult c := by
  by_cases h : c = b
  · simp [applyAction, probe, h, Real.exp_log hr]
  · simp [applyAction, probe, h]

/-- The scalar response is the signed change of incident cost. -/
theorem probe_harm (actor i : AgentId) (b : BondId) (r : ℝ)
    (hr : 0 < r) (L : BondLedger) :
    harm actor i (probe actor b r) L rfl =
      if b ∈ L.incidentBonds i then response r (L.mult b) else 0 := by
  unfold harm BondLedger.agentCost
  rw [applyAction_incidentBonds, ← Finset.sum_sub_distrib]
  calc
    _ = (L.incidentBonds i).sum
        (fun c => if c = b then response r (L.mult b) else 0) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [probe_mult actor b c r hr L]
      by_cases h : c = b
      · simp [h, response, mul_comm]
      · simp [h]
    _ = _ := by simp

/-- First and second incremental harms from the same positive actuator
identify incidence, even when the first response happens to vanish. -/
theorem incidence_iff_two_probe_response (actor i : AgentId) (b : BondId)
    (r : ℝ) (hr : 1 < r) (L : BondLedger) :
    b ∈ L.incidentBonds i ↔
      harm actor i (probe actor b r) L rfl ≠ 0 ∨
      harm actor i (probe actor b r) (applyAction (probe actor b r) L) rfl ≠ 0 := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  rw [probe_harm actor i b r hr0 L,
    probe_harm actor i b r hr0 (applyAction (probe actor b r) L),
    applyAction_incidentBonds, probe_mult actor b b r hr0 L]
  simp only [ite_true]
  by_cases hb : b ∈ L.incidentBonds i
  · simp only [hb, ite_true, true_iff]
    have hx : 0 < L.mult b := L.mult_pos (Finset.mem_filter.mp hb).1
    have h := successive_responses_not_both_zero hr hx
    simpa only [not_and_or, mul_comm] using h
  · simp [hb]

/-- The same literal action changes the participant's signed flow by the
source indicator minus the destination indicator, including self-loops. -/
theorem probe_netLogFlow (actor i : AgentId) (b : BondId) (r : ℝ)
    (L : BondLedger) :
    netLogFlow (applyAction (probe actor b r) L) i - netLogFlow L i =
      (if b ∈ L.bonds ∧ L.src b = i then Real.log r else 0) -
      (if b ∈ L.bonds ∧ L.dst b = i then Real.log r else 0) := by
  have hsum (s : Finset BondId) (hs : ∀ c ∈ s, c ∈ L.bonds) :
      s.sum (fun c => (applyAction (probe actor b r) L).logFlow c) -
        s.sum L.logFlow = if b ∈ s then Real.log r else 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = s.sum (fun c => if c = b then Real.log r else 0) := by
        apply Finset.sum_congr rfl
        intro c hc
        simp only [BondLedger.logFlow, applyAction_mult]
        rw [Real.log_mul (L.mult_pos (hs c hc)).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        simp [probe]
      _ = _ := by simp
  have hs := hsum (L.bonds.filter (fun c => L.src c = i))
    (fun c hc => (Finset.mem_filter.mp hc).1)
  have hd := hsum (L.bonds.filter (fun c => L.dst c = i))
    (fun c hc => (Finset.mem_filter.mp hc).1)
  simp only [Finset.mem_filter] at hs hd
  unfold netLogFlow
  change
    (L.bonds.filter (fun c => L.src c = i)).sum
        (fun c => (applyAction (probe actor b r) L).logFlow c) -
      (L.bonds.filter (fun c => L.dst c = i)).sum
        (fun c => (applyAction (probe actor b r) L).logFlow c) -
      ((L.bonds.filter (fun c => L.src c = i)).sum L.logFlow -
       (L.bonds.filter (fun c => L.dst c = i)).sum L.logFlow) = _
  linarith

theorem active_multiplier_recovered (actor i : AgentId) (b : BondId)
    (r : ℝ) (hr : 1 < r) {L M : BondLedger}
    (hbL : b ∈ L.incidentBonds i) (hbM : b ∈ M.incidentBonds i)
    (h : harm actor i (probe actor b r) L rfl =
      harm actor i (probe actor b r) M rfl) : L.mult b = M.mult b := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  rw [probe_harm actor i b r hr0 L, probe_harm actor i b r hr0 M,
    if_pos hbL, if_pos hbM] at h
  exact response_injective hr
    (L.mult_pos (Finset.mem_filter.mp hbL).1)
    (M.mult_pos (Finset.mem_filter.mp hbM).1) h

/-- A positive single-bond strain does not conserve the sum of log strains. -/
theorem positive_probe_not_sigmaBalanced (actor : AgentId) (b : BondId)
    (r : ℝ) (hr : 1 < r) : ¬ (probe actor b r).sigmaBalanced := by
  have hlog : 0 < Real.log r := Real.log_pos hr
  simpa [ActionSpec.sigmaBalanced, ActionSpec.totalLogStrain, probe]
    using hlog.ne'

/-- Values on dormant bonds have no bearing on the current active ledger. -/
def ActiveEquivalent (L M : BondLedger) : Prop :=
  L.bonds = M.bonds ∧ ∀ b ∈ L.bonds,
    L.mult b = M.mult b ∧ L.src b = M.src b ∧ L.dst b = M.dst b

theorem activeEquivalent_applyAction (action : ActionSpec) {L M : BondLedger}
    (h : ActiveEquivalent L M) :
    ActiveEquivalent (applyAction action L) (applyAction action M) := by
  refine ⟨h.1, ?_⟩
  intro b hb
  rcases h.2 b hb with ⟨hm, hs, hd⟩
  exact ⟨congrArg (fun x => x * Real.exp (action.logStrain b)) hm, hs, hd⟩

/-- Equality on all active bonds follows from the two signed cost increments
and the additional signed flow increment, with the same calibration on both
ledgers. The flow term vanishes on a loop. Incidence still locates the loop. -/
theorem active_ledger_recovered (actor : AgentId) {r : ℝ} (hr : 1 < r)
    {L M : BondLedger}
    (first : ∀ i b, harm actor i (probe actor b r) L rfl =
      harm actor i (probe actor b r) M rfl)
    (second : ∀ i b,
      harm actor i (probe actor b r) (applyAction (probe actor b r) L) rfl =
      harm actor i (probe actor b r) (applyAction (probe actor b r) M) rfl)
    (flow : ∀ i b,
      netLogFlow (applyAction (probe actor b r) L) i - netLogFlow L i =
      netLogFlow (applyAction (probe actor b r) M) i - netLogFlow M i) :
    ActiveEquivalent L M := by
  have inc (i : AgentId) (b : BondId) :
      b ∈ L.incidentBonds i ↔ b ∈ M.incidentBonds i := by
    rw [incidence_iff_two_probe_response actor i b r hr L,
      incidence_iff_two_probe_response actor i b r hr M, first i b, second i b]
  have bonds : L.bonds = M.bonds := by
    ext b
    constructor
    · intro hb
      exact (Finset.mem_filter.mp ((inc (L.src b) b).mp
        (Finset.mem_filter.mpr ⟨hb, Or.inl rfl⟩))).1
    · intro hb
      exact (Finset.mem_filter.mp ((inc (M.src b) b).mpr
        (Finset.mem_filter.mpr ⟨hb, Or.inl rfl⟩))).1
  refine ⟨bonds, ?_⟩
  intro b hb
  have hb' : b ∈ M.bonds := bonds ▸ hb
  have hs : b ∈ L.incidentBonds (L.src b) := Finset.mem_filter.mpr ⟨hb, Or.inl rfl⟩
  have hd : b ∈ L.incidentBonds (L.dst b) := Finset.mem_filter.mpr ⟨hb, Or.inr rfl⟩
  have hs' := (inc (L.src b) b).mp hs
  have hd' := (inc (L.dst b) b).mp hd
  have hlog : 0 < Real.log r := Real.log_pos hr
  have signed (i : AgentId) :
      (if L.src b = i then Real.log r else 0) - (if L.dst b = i then Real.log r else 0) =
      (if M.src b = i then Real.log r else 0) - (if M.dst b = i then Real.log r else 0) := by
    have h := flow i b
    rw [probe_netLogFlow, probe_netLogFlow] at h
    simpa only [hb, hb', true_and] using h
  refine ⟨active_multiplier_recovered actor (L.src b) b r hr hs hs' (first _ _), ?_, ?_⟩
  · by_contra ne
    have other := (Finset.mem_filter.mp hs').2.resolve_left (Ne.symm ne)
    have h := signed (L.src b)
    rw [if_pos rfl, if_neg (Ne.symm ne), if_pos other] at h
    split at h <;> linarith
  · by_contra ne
    have other := (Finset.mem_filter.mp hd').2.resolve_right (Ne.symm ne)
    have h := signed (L.dst b)
    rw [if_pos rfl, if_neg (Ne.symm ne), if_pos other] at h
    split at h <;> linarith

/-! ## Economic comparisons on the same bonds -/

/-- A finite chart designates separate asset and liability accounts at the
two endpoints of each relationship. -/
structure Chart (n k E : ℕ) where
  src : Fin E → Fin n
  dst : Fin E → Fin n
  src_ne_dst : ∀ e, src e ≠ dst e
  assetAcct : Fin E → Fin k
  liabAcct : Fin E → Fin k
  asset_inj : ∀ e e', src e = src e' → assetAcct e = assetAcct e' → e = e'
  liab_inj : ∀ e e', dst e = dst e' → liabAcct e = liabAcct e' → e = e'
  asset_ne_liab : ∀ e e', src e = dst e' → assetAcct e ≠ liabAcct e'

variable {n k E : ℕ} {X : Type*}

open Finset in
def bondIds (E : ℕ) : Finset BondId :=
  (univ : Finset (Fin E)).map Fin.valEmbedding

theorem mem_bondIds_iff {E : ℕ} {b : ℕ} : b ∈ bondIds E ↔ b < E := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨e, _, rfl⟩
    exact e.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩

/-- Each active bond has the positive multiplier given by the exponential of its profile. -/
def ofFlow (C : Chart n k E) (t : Fin E → ℝ) : BondLedger where
  bonds := bondIds E
  mult := fun b => if h : b < E then Real.exp (t ⟨b, h⟩) else 1
  src := fun b => if h : b < E then (C.src ⟨b, h⟩).val else 0
  dst := fun b => if h : b < E then (C.dst ⟨b, h⟩).val else 0
  mult_pos := by
    intro b hb
    have hlt : b < E := (mem_bondIds_iff (E := E)).mp hb
    simp [hlt, Real.exp_pos]

theorem ofFlow_mult (C : Chart n k E) (t : Fin E → ℝ) (e : Fin E) :
    (ofFlow C t).mult e.val = Real.exp (t e) := by
  simp [ofFlow, e.isLt]

def rewriteAction (actor : AgentId) (δ : Fin E → ℝ) : ActionSpec where
  agent := actor
  support := bondIds E
  logStrain := fun b => if h : b < E then δ ⟨b, h⟩ else 0
  logStrain_zero_of_not_mem := by
    intro b hb
    have : ¬ b < E := fun hlt => hb ((mem_bondIds_iff (E := E)).mpr hlt)
    simp [this]

def reading (C : Chart n k E) (profile : X → Fin E → ℝ) (s : X) : BondLedger :=
  ofFlow C (profile s)

/-- The supplied actor changes the log profile by the difference of its values. -/
def effect (profile : X → Fin E → ℝ) (actor : Fin n) (s t : X) : ActionSpec :=
  rewriteAction actor.val (fun e => profile t e - profile s e)

theorem effect_actor (profile : X → Fin E → ℝ) (actor : Fin n) (s t : X) :
    (effect profile actor s t).agent = actor.val := rfl

theorem ledger_ext {L M : BondLedger} (hb : L.bonds = M.bonds)
    (hm : L.mult = M.mult) (hs : L.src = M.src) (hd : L.dst = M.dst) : L = M := by
  cases L
  cases M
  cases hb
  cases hm
  cases hs
  cases hd
  rfl

/-- The economic successor and the result of the bond action are equal as ledgers. -/
theorem effect_realizes (C : Chart n k E) (profile : X → Fin E → ℝ)
    (actor : Fin n) (s t : X) :
    applyAction (effect profile actor s t) (reading C profile s) = reading C profile t := by
  refine ledger_ext (L := applyAction (effect profile actor s t) (reading C profile s))
    (M := reading C profile t) rfl ?_ rfl rfl
  funext b
  by_cases hb : b < E
  · simp only [effect, reading, ofFlow, applyAction_mult, rewriteAction, hb, dif_pos]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [effect, reading, ofFlow, applyAction_mult, rewriteAction, hb]

/-- Any action realizing the same readings must have these active strains. -/
theorem active_strain_forced (C : Chart n k E) (profile : X → Fin E → ℝ)
    (s t : X) (a : ActionSpec)
    (h : applyAction a (reading C profile s) = reading C profile t) (e : Fin E) :
    a.logStrain e.val = profile t e - profile s e := by
  have hm := congrArg (fun L : BondLedger => L.mult e.val) h
  change (ofFlow C (profile s)).mult e.val * Real.exp (a.logStrain e.val) =
    (ofFlow C (profile t)).mult e.val at hm
  rw [ofFlow_mult, ofFlow_mult, ← Real.exp_add] at hm
  have he := Real.exp_injective hm
  linarith

theorem reading_injective (C : Chart n k E) (profile : X → Fin E → ℝ)
    {s t : X} (h : reading C profile s = reading C profile t) : profile s = profile t := by
  funext e
  have he := congrArg (fun L : BondLedger => L.mult e.val) h
  change (ofFlow C (profile s)).mult e.val = (ofFlow C (profile t)).mult e.val at he
  rw [ofFlow_mult, ofFlow_mult] at he
  exact Real.exp_injective he

theorem effect_harm (C : Chart n k E) (profile : X → Fin E → ℝ)
    (actor patient : Fin n) (s t : X) :
    harm actor.val patient.val (effect profile actor s t) (reading C profile s) rfl =
      (reading C profile t).agentCost patient.val -
        (reading C profile s).agentCost patient.val := by
  unfold harm
  rw [effect_realizes]

theorem effect_composes (C : Chart n k E) (profile : X → Fin E → ℝ)
    (a b : Fin n) (s t u : X) :
    applyAction (effect profile b t u)
      (applyAction (effect profile a s t) (reading C profile s)) = reading C profile u := by
  rw [effect_realizes, effect_realizes]

/-- A positive actual quantity and a positive required quantity on each bond. -/
structure Comparison (X : Type*) (E : ℕ) where
  actual : X → Fin E → ℝ
  required : X → Fin E → ℝ
  actual_pos : ∀ s e, 0 < actual s e
  required_pos : ∀ s e, 0 < required s e

def Comparison.profile (Q : Comparison X E) (s : X) (e : Fin E) : ℝ :=
  Real.log (Q.actual s e / Q.required s e)

theorem comparison_multiplier (C : Chart n k E) (Q : Comparison X E) (s : X) (e : Fin E) :
    (reading C Q.profile s).mult e.val = Q.actual s e / Q.required s e := by
  rw [reading, ofFlow_mult, Comparison.profile,
    Real.exp_log (div_pos (Q.actual_pos s e) (Q.required_pos s e))]

theorem comparison_zero_iff (Q : Comparison X E) (s : X) (e : Fin E) :
    Q.profile s e = 0 ↔ Q.actual s e = Q.required s e := by
  constructor
  · intro h
    have he := congrArg Real.exp h
    rw [Comparison.profile, Real.exp_log (div_pos (Q.actual_pos s e) (Q.required_pos s e)),
      Real.exp_zero] at he
    simpa using (div_eq_iff (ne_of_gt (Q.required_pos s e))).mp he
  · intro h
    simp [Comparison.profile, h, ne_of_gt (Q.required_pos s e)]

theorem common_units_cancel (a b u : ℝ) (hu : u ≠ 0) :
    Real.log ((u * a) / (u * b)) = Real.log (a / b) := by
  rw [mul_div_mul_left _ _ hu]

/-- Signed harm over a finite observed state/actor history. -/
def netHarm (C : Chart n k E) (profile : X → Fin E → ℝ)
    (world : ℕ → X) (actor : ℕ → Fin n) (patient : Fin n) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, harm (actor j).val patient.val
    (effect profile (actor j) (world j) (world (j + 1))) (reading C profile (world j)) rfl

theorem net_harm_telescopes (C : Chart n k E) (profile : X → Fin E → ℝ)
    (world : ℕ → X) (actor : ℕ → Fin n) (patient : Fin n) (N : ℕ) :
    netHarm C profile world actor patient N =
      (reading C profile (world N)).agentCost patient.val -
        (reading C profile (world 0)).agentCost patient.val := by
  induction N with
  | zero => simp [netHarm]
  | succ N ih =>
      unfold netHarm at ih ⊢
      rw [Finset.sum_range_succ, ih, effect_harm]
      ring

def EverHarmed (C : Chart n k E) (profile : X → Fin E → ℝ)
    (world : ℕ → X) (actor : ℕ → Fin n) (patient : Fin n) (N : ℕ) : Prop :=
  ∃ j, j < N ∧ 0 < harm (actor j).val patient.val
    (effect profile (actor j) (world j) (world (j + 1))) (reading C profile (world j)) rfl

theorem ever_harmed_succ (C : Chart n k E) (profile : X → Fin E → ℝ)
    (world : ℕ → X) (actor : ℕ → Fin n) (patient : Fin n) (N : ℕ) :
    EverHarmed C profile world actor patient (N + 1) ↔
      EverHarmed C profile world actor patient N ∨
      0 < harm (actor N).val patient.val
        (effect profile (actor N) (world N) (world (N + 1)))
          (reading C profile (world N)) rfl := by
  constructor
  · rintro ⟨j, hj, hh⟩
    by_cases hlt : j < N
    · exact Or.inl ⟨j, hlt, hh⟩
    · have he : j = N := by omega
      exact Or.inr (he ▸ hh)
  · rintro (⟨j, hj, hh⟩ | hh)
    · exact ⟨j, by omega, hh⟩
    · exact ⟨N, by omega, hh⟩

end
end RecognitionPhysics.Ethics.Effects
