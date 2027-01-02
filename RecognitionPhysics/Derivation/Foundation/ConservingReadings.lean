import RecognitionPhysics.Ethics.ConservingPair

/-!
# Which conserving changes distinguish multipliers?

The active bond identifiers and the sum of their log flows are given.
Each comparison uses a fixed strain on one active bond and its negative
on a second active bond. Read the change in cost of the whole ledger,
counting each bond once. Source and destination labels do not enter
this reading. Access to each comparison is a hypothesis.
-/

namespace RecognitionPhysics.Derivation.Foundation.ConservingReadings

open RecognitionPhysics.Ethics
open Cost BondConservation BondLedger Harm

noncomputable section

def shift (actor : AgentId) (t : ℝ) (a b : BondId) : ActionSpec where
  agent := actor
  support := {a,b}
  logStrain i := if i = a then t else if i = b then -t else 0
  logStrain_zero_of_not_mem := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [hc.1, hc.2]

theorem balanced (actor : AgentId) (t : ℝ) {a b : BondId} (h : a ≠ b) :
    (shift actor t a b).sigmaBalanced := by
  simp [ActionSpec.sigmaBalanced, ActionSpec.totalLogStrain, shift, h, h.symm]

def total (L : BondLedger) : ℝ := ∑ c ∈ L.bonds, L.logFlow c

theorem conserved (actor : AgentId) (t : ℝ) {L : BondLedger} {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (h : a ≠ b) :
    total (applyAction (shift actor t a b) L) = total L := by
  apply conserved_logFlow _ _ _ (balanced actor t h)
  intro c hc
  change c ∈ ({a,b} : Finset BondId) at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> assumption

def reading (actor : AgentId) (t : ℝ) (L : BondLedger) (a b : BondId) : ℝ :=
  (applyAction (shift actor t a b) L).cost - L.cost

def jump (t x : ℝ) : ℝ := Real.cosh (x + t) - Real.cosh x

theorem reflected (t x : ℝ) : jump (-t) x = jump t (-x) := by
  rw [jump, jump, show -x + t = -(x + -t) by ring, Real.cosh_neg, Real.cosh_neg]

theorem jump_as_response (t x : ℝ) :
    jump t x = Effects.response (Real.exp t) (Real.exp x) := by
  have v (y : ℝ) : Jcost (Real.exp y) = Real.cosh y - 1 := by
    rw [Jcost, Real.cosh_eq, Real.exp_neg]
  rw [Effects.response, ← Real.exp_add, add_comm t, v, v, jump]
  ring

theorem increasing {t : ℝ} (ht : 0 < t) : StrictMono (jump t) := by
  intro u v huv
  rw [jump_as_response, jump_as_response]
  exact Effects.response_strictMono (Real.one_lt_exp_iff.mpr ht)
    (Real.exp_pos u) (Real.exp_pos v) (Real.exp_lt_exp.mpr huv)

theorem reading_eq (actor : AgentId) (t : ℝ) {L : BondLedger} {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (h : a ≠ b) :
    reading actor t L a b = jump t (L.logFlow a) + jump t (-L.logFlow b) := by
  let f := fun c => Jcost ((applyAction (shift actor t a b) L).mult c)
  let g := fun c => Jcost (L.mult c)
  have same : ∀ c, c ≠ a → c ≠ b → f c = g c := by
    intro c h₁ h₂
    simp [f, g, shift, h₁, h₂]
  change L.bonds.sum f - L.bonds.sum g = _
  rw [ConservingPair.sum_change L.bonds f g h same, if_pos ha, if_pos hb,
    ← reflected, jump_as_response, jump_as_response, logFlow, logFlow,
    Real.exp_log (L.mult_pos ha), Real.exp_log (L.mult_pos hb)]
  simp [f, g, shift, h.symm, Effects.response, mul_comm]

/-- Every nontrivial cut of the active bonds is crossed in at least one
direction. Vertices here are bonds. -/
def Crosses (S : Finset BondId) (E : BondId → BondId → Prop) : Prop :=
  ∀ U ⊆ S, U.Nonempty → (S \ U).Nonempty →
    ∃ a ∈ U, ∃ b ∈ S \ U, E a b ∨ E b a

def Agrees (actor : AgentId) (t : ℝ) (E : BondId → BondId → Prop)
    (L M : BondLedger) : Prop :=
  ∀ a ∈ L.bonds, ∀ b ∈ L.bonds, a ≠ b → E a b →
    reading actor t L a b = reading actor t M a b

theorem edge_order (actor : AgentId) {t : ℝ} (ht : 0 < t)
    {L M : BondLedger} (hs : L.bonds = M.bonds) {a b : BondId}
    (ha : a ∈ L.bonds) (hb : b ∈ L.bonds) (h : a ≠ b)
    (eq : reading actor t L a b = reading actor t M a b) :
    L.logFlow a < M.logFlow a ↔ L.logFlow b < M.logFlow b := by
  rw [reading_eq actor t ha hb h, reading_eq actor t (hs ▸ ha) (hs ▸ hb) h] at eq
  constructor
  · intro h₁
    by_contra! h₂
    linarith [increasing ht h₁, (increasing ht).monotone (neg_le_neg h₂)]
  · intro h₂
    by_contra! h₁
    linarith [(increasing ht).monotone h₁, increasing ht (neg_lt_neg h₂)]

theorem no_increase (actor : AgentId) {t : ℝ} (ht : 0 < t)
    {E : BondId → BondId → Prop} {L M : BondLedger} (hs : L.bonds = M.bonds)
    (linked : Crosses L.bonds E) (mass : total L = total M)
    (same : Agrees actor t E L M) (i : BondId) (hi : i ∈ L.bonds) :
    M.logFlow i ≤ L.logFlow i := by
  by_contra! inc
  let U := L.bonds.filter fun c => L.logFlow c < M.logFlow c
  have inU (c) : c ∈ U ↔ c ∈ L.bonds ∧ L.logFlow c < M.logFlow c := Finset.mem_filter
  have outside : (L.bonds \ U).Nonempty := by
    by_contra no
    have lt : (∑ c ∈ L.bonds, L.logFlow c) < ∑ c ∈ L.bonds, M.logFlow c := by
      apply Finset.sum_lt_sum_of_nonempty (show L.bonds.Nonempty from ⟨i,hi⟩)
      intro c hc
      by_contra bad
      exact no ⟨c, Finset.mem_sdiff.mpr ⟨hc, fun x => bad ((inU c).mp x).2⟩⟩
    unfold total at mass
    rw [← hs] at mass
    exact lt.ne mass
  obtain ⟨a, ha, b, hb, he⟩ :=
    linked U (Finset.filter_subset _ _) ⟨i, (inU i).mpr ⟨hi,inc⟩⟩ outside
  obtain ⟨hbS,hbU⟩ := Finset.mem_sdiff.mp hb
  have h : a ≠ b := fun eq => hbU (eq ▸ ha)
  obtain ⟨haS,haL⟩ := (inU a).mp ha
  refine hbU ((inU b).mpr ⟨hbS,?_⟩)
  rcases he with he | he
  · exact (edge_order actor ht hs haS hbS h (same a haS b hbS h he)).mp haL
  · exact (edge_order actor ht hs hbS haS h.symm (same b hbS a haS h.symm he)).mpr haL

theorem recover (actor : AgentId) {t : ℝ} (ht : 0 < t)
    {E : BondId → BondId → Prop} {L M : BondLedger} (hs : L.bonds = M.bonds)
    (linked : Crosses L.bonds E) (mass : total L = total M)
    (same : Agrees actor t E L M) (i : BondId) (hi : i ∈ L.bonds) :
    L.mult i = M.mult i := by
  have rev : Agrees actor t E M L := by
    intro a ha b hb h e
    exact (same a (hs.symm ▸ ha) b (hs.symm ▸ hb) h e).symm
  have h₁ := no_increase actor ht hs linked mass same i hi
  have h₂ := no_increase actor ht hs.symm (hs ▸ linked) mass.symm rev i (hs ▸ hi)
  have hlog := congrArg Real.exp (le_antisymm h₂ h₁)
  simpa only [logFlow, Real.exp_log (L.mult_pos hi),
    Real.exp_log (M.mult_pos (hs ▸ hi))] using hlog

end
end RecognitionPhysics.Derivation.Foundation.ConservingReadings
