import RecognitionPhysics.Derivation.Foundation.ConservingReadings

/-!
# What a missing comparison leaves undetermined

Keep the same bonds and their directed endpoints. Give every bond on
one side of a cut one log flow, every bond on the other side a second
log flow. Choose these two values to make the total zero. Negating both
flows preserves all individual bond costs. Any comparison confined to
one side of the cut gives the same change in the cost of the whole.
-/

namespace RecognitionPhysics.Derivation.Foundation.ConservingReadings

open RecognitionPhysics.Ethics
open Cost BondConservation BondLedger Harm

noncomputable section

def assign (L : BondLedger) (x : BondId → ℝ) : BondLedger where
  bonds := L.bonds
  mult i := Real.exp (x i)
  src := L.src
  dst := L.dst
  mult_pos := by intro i _; exact Real.exp_pos _

theorem flow_assign (L : BondLedger) (x : BondId → ℝ) (i : BondId) :
    (assign L x).logFlow i = x i := Real.log_exp _

theorem total_assign (L : BondLedger) (x : BondId → ℝ) :
    total (assign L x) = ∑ i ∈ L.bonds, x i := by
  unfold total
  exact Finset.sum_congr rfl fun i _ => flow_assign L x i

theorem same_cost (L : BondLedger) (x : BondId → ℝ) (i : BondId) :
    Jcost ((assign L x).mult i) = Jcost ((assign L (-x)).mult i) := by
  simp [assign, Jcost, Real.exp_neg, add_comm]

theorem same_incident_cost (L : BondLedger) (x : BondId → ℝ) (i : AgentId) :
    (assign L x).agentCost i = (assign L (-x)).agentCost i := by
  exact Finset.sum_congr rfl fun c _ => same_cost L x c

theorem inverted (L : BondLedger) (x : BondId → ℝ) {E : BondId → BondId → Prop}
    (flat : ∀ a ∈ L.bonds, ∀ b ∈ L.bonds, E a b → x a = x b)
    (actor : AgentId) (t : ℝ) :
    Agrees actor t E (assign L x) (assign L (-x)) := by
  intro a ha b hb h e
  rw [reading_eq actor t ha hb h,
    reading_eq actor t (L := assign L (-x)) ha hb h]
  simp only [flow_assign, Pi.neg_apply, neg_neg, flat a ha b hb e, add_comm]

theorem differs (L : BondLedger) (x : BondId → ℝ) (i : BondId) (hi : 0 < x i) :
    (assign L x).mult i ≠ (assign L (-x)).mult i := by
  change Real.exp (x i) ≠ Real.exp (-x i)
  exact ne_of_gt (Real.exp_lt_exp.mpr (by linarith))

/-- Knowing all these changes, even with every individual initial cost,
does not in general supply the total log flow. -/
theorem missing_total (L : BondLedger) (hne : L.bonds.Nonempty) :
    ∃ x : BondId → ℝ, total (assign L x) ≠ total (assign L (-x)) ∧
      (∀ i, (assign L x).agentCost i = (assign L (-x)).agentCost i) ∧
      (∀ actor t E, Agrees actor t E (assign L x) (assign L (-x))) ∧
      ∀ i ∈ L.bonds, (assign L x).mult i ≠ (assign L (-x)).mult i := by
  let x : BondId → ℝ := fun _ => 1
  refine ⟨x, ?_, same_incident_cost L x, ?_, fun i _ => differs L x i zero_lt_one⟩
  · have hp : (0 : ℝ) < L.bonds.card := by exact_mod_cast Finset.card_pos.mpr hne
    rw [total_assign, total_assign]
    simp only [x, Pi.neg_apply, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    linarith
  · exact fun actor t _ => inverted L x (fun _ _ _ _ _ => rfl) actor t

def splitFlow (S U : Finset BondId) (i : BondId) : ℝ :=
  if i ∈ U then ((S \ U).card : ℝ) else -(U.card : ℝ)

theorem sum_split (S U : Finset BondId) (sub : U ⊆ S) :
    (∑ i ∈ S, splitFlow S U i) = 0 := by
  have left : (∑ i ∈ U, splitFlow S U i) = U.card * ((S \ U).card : ℝ) := by
    calc
      _ = ∑ _i ∈ U, ((S \ U).card : ℝ) :=
        Finset.sum_congr rfl fun i hi => if_pos hi
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have right : (∑ i ∈ S \ U, splitFlow S U i) = (S \ U).card * -(U.card : ℝ) := by
    calc
      _ = ∑ _i ∈ S \ U, -(U.card : ℝ) :=
        Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_sdiff sub, right, left]
  ring

theorem missing_cut (L : BondLedger) {E : BondId → BondId → Prop}
    (miss : ¬ Crosses L.bonds E) :
    ∃ x : BondId → ℝ, total (assign L x) = 0 ∧ total (assign L (-x)) = 0 ∧
      (∀ i, (assign L x).agentCost i = (assign L (-x)).agentCost i) ∧
      (∀ actor t, Agrees actor t E (assign L x) (assign L (-x))) ∧
      ∃ i ∈ L.bonds, (assign L x).mult i ≠ (assign L (-x)).mult i := by
  unfold Crosses at miss
  push Not at miss
  obtain ⟨U, sub, hU, hV, none⟩ := miss
  let x := splitFlow L.bonds U
  have zero : (∑ i ∈ L.bonds, x i) = 0 := sum_split _ _ sub
  have flat : ∀ a ∈ L.bonds, ∀ b ∈ L.bonds, E a b → x a = x b := by
    intro a ha b hb e
    by_cases hua : a ∈ U <;> by_cases hub : b ∈ U
    · simp [x,splitFlow,hua,hub]
    · exact ((none a hua b (Finset.mem_sdiff.mpr ⟨hb,hub⟩)).1 e).elim
    · exact ((none b hub a (Finset.mem_sdiff.mpr ⟨ha,hua⟩)).2 e).elim
    · simp [x,splitFlow,hua,hub]
  refine ⟨x, (total_assign L x).trans zero, ?_, same_incident_cost L x,
    inverted L x flat, ?_⟩
  · rw [total_assign]
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, zero, neg_zero]
  · obtain ⟨i,hi⟩ := hU
    refine ⟨i,sub hi,differs L x i ?_⟩
    simp only [x, splitFlow, if_pos hi]
    exact_mod_cast Finset.card_pos.mpr hV

/-- Identification is tested on a fixed directed ledger with arbitrary
real log flows. The initial total is known. -/
def Identifies (L : BondLedger) (E : BondId → BondId → Prop)
    (actor : AgentId) (t : ℝ) : Prop :=
  ∀ x y, total (assign L x) = total (assign L y) →
    Agrees actor t E (assign L x) (assign L y) →
    ∀ i ∈ L.bonds, (assign L x).mult i = (assign L y).mult i

theorem identifies_iff (L : BondLedger) (E : BondId → BondId → Prop)
    (actor : AgentId) {t : ℝ} (ht : 0 < t) :
    Identifies L E actor t ↔ Crosses L.bonds E := by
  constructor
  · intro id
    by_contra hc
    obtain ⟨x, h₁, h₂, _, same, i, hi, hne⟩ := missing_cut L hc
    exact hne (id x (-x) (h₁.trans h₂.symm) (same actor t) i hi)
  · intro h x y flow same i hi
    exact recover actor ht (L := assign L x) (M := assign L y) rfl h flow same i hi

end
end RecognitionPhysics.Derivation.Foundation.ConservingReadings
