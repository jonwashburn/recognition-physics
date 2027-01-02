import RecognitionPhysics.Derivation.Economics.ResourceOrder

/-!
# How many consumptions can two people reach together?

The effort requirement makes some material unavailable to the
participants. Transfers move ready units only. The budget below counts
each stock once, and distinguishes blocked raw material from material
that can still support consumption.
-/

namespace RecognitionPhysics.Derivation.Economics.SharedResource

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ConsumptionCapacity ResourceTests ResourceOrder

def usable (x : Stock) : ℕ := x.ready + x.stored + 2 * min x.raw x.effort

def budget (s : PhysicalState) : ℕ := usable s.alice + usable s.bob

def blocked (x : Stock) : ℕ := 2 * (x.raw - x.effort)

def spentUnits (s : PhysicalState) : ℕ := s.alice.consumed + s.bob.consumed

def Allocation (s : PhysicalState) (m n : ℕ) : Prop :=
  ∃ as t, Execution s as t ∧ t.alice.consumed = s.alice.consumed + m ∧
    t.bob.consumed = s.bob.consumed + n

variable {x y : Stock} {s t : PhysicalState} {m n : ℕ}

theorem material_split (s : PhysicalState) :
    s.material = budget s + spentUnits s + blocked s.alice + blocked s.bob := by
  simp only [PhysicalState.material,Stock.material,usable,budget,spentUnits,blocked]
  omega

theorem monotone (h : ∀ as, Feasible s as → Feasible t as) : budget s ≤ budget t := by
  have := included_iff.mpr h
  simp only [budget,usable,Included,Below] at *
  omega

theorem local_invariant {a} (h : LocalStep a x y) :
    usable x + x.consumed = usable y + y.consumed := by
  cases h <;> simp only [usable] <;> omega

theorem invariant {a} (h : PhysicalStep a s t) :
    budget s + spentUnits s = budget t + spentUnits t := by
  cases h with
  | alice b hx =>
      have := local_invariant hx
      simp only [budget,spentUnits]
      omega
  | bob b hy =>
      have := local_invariant hy
      simp only [budget,spentUnits]
      omega
  | toBob =>
      simp only [budget,spentUnits,usable]
      omega
  | toAlice =>
      simp only [budget,spentUnits,usable]
      omega

theorem conservation {as} (h : Execution s as t) :
    budget s + spentUnits s = budget t + spentUnits t := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact (invariant h).trans ih

theorem upper_bound (h : Allocation s m n) : m + n ≤ budget s := by
  obtain ⟨_,_,h,ha,hb⟩ := h
  have := conservation h
  unfold spentUnits at this
  omega

theorem make_ready (hx : 0 < usable x) :
    ∃ a y, LocalStep a x y ∧ 0 < y.ready ∧ y.consumed = x.consumed := by
  obtain ⟨r,f,q,c,e,k⟩ := x
  simp only [usable] at hx
  cases f with
  | succ f => exact ⟨_,_,.wait _,Nat.succ_pos _,rfl⟩
  | zero =>
      cases q with
      | succ q => exact ⟨_,_,.retrieve r 0 q c e k,Nat.succ_pos _,rfl⟩
      | zero =>
          cases r with
          | zero => omega
          | succ r =>
              cases e with
              | zero => omega
              | succ e => exact ⟨_,_,.produce r 0 0 c e k,Nat.succ_pos 1,rfl⟩

theorem ready_somewhere (h : 0 < budget s) :
    ∃ a t, PhysicalStep a s t ∧ (0 < t.alice.ready ∨ 0 < t.bob.ready) ∧
      t.alice.consumed = s.alice.consumed ∧ t.bob.consumed = s.bob.consumed := by
  obtain ⟨x,y⟩ := s
  simp only [budget] at h
  by_cases ha : 0 < usable x
  · obtain ⟨a,b,hb,hf,hc⟩ := make_ready ha
    exact ⟨_,_,.alice y hb,.inl hf,hc,rfl⟩
  · obtain ⟨a,b,hb,hf,hc⟩ := make_ready (x := y) (by omega)
    exact ⟨_,_,.bob x hb,.inr hf,rfl,hc⟩

end RecognitionPhysics.Derivation.Economics.SharedResource
