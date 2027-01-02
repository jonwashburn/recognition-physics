import RecognitionPhysics.Economics.Foundation.ResourceDynamics

/-!
# What can a participant consume?

The actions here belong to the two-person resource model. One participant
may retrieve and consume but may neither produce nor transfer. The number
of consumptions that can be completed is determined by the stock. This is
a question about possible executions before any cost or valuation enters.
-/

namespace RecognitionPhysics.Derivation.Economics.ConsumptionCapacity

open RecognitionPhysics.Economics.Foundation.ResourceDynamics

/-- Counts consumptions, including any intervening retrievals. -/
inductive Menu (i : Person) : List Action → ℕ → Prop where
  | stop : Menu i [] 0
  | take {as : List Action} {n : ℕ} (rest : Menu i as n) :
      Menu i (.local i .consume :: as) (n + 1)
  | fetch {as : List Action} {n : ℕ} (rest : Menu i as n) :
      Menu i (.local i .retrieve :: as) n

def CanTake (s : PhysicalState) (i : Person) (n : ℕ) : Prop :=
  ∃ as t, Menu i as n ∧ Execution s as t

abbrev amount (s : PhysicalState) (i : Person) : ℕ := (s.stock i).available

variable {s t : PhysicalState} {i : Person} {a : LocalAction} {n : ℕ}

theorem own_step (h : PhysicalStep (.local i a) s t) :
    LocalStep a (s.stock i) (t.stock i) := by
  cases h with
  | alice b ha => exact ha
  | bob b hb => exact hb

theorem lift_step {b : Stock} (h : LocalStep a (s.stock i) b) :
    ∃ u, PhysicalStep (.local i a) s u ∧ u.stock i = b := by
  obtain ⟨x,y⟩ := s
  fin_cases i
  · exact ⟨⟨b,y⟩, .alice _ h, rfl⟩
  · exact ⟨⟨x,b⟩, .bob _ h, rfl⟩

theorem remaining {as : List Action} (hm : Menu i as n) (h : Execution s as t) :
    amount t i + n = amount s i := by
  induction hm generalizing s with
  | stop => cases h; rfl
  | take _ ih =>
      cases h with
      | cons hs ht =>
          have h1 := ih ht
          have h2 := own_step hs
          unfold amount at *
          have drop : ∀ {x y}, LocalStep .consume x y → y.available + 1 = x.available := by
            intro x y hy
            cases hy
            simp only [Stock.available]
            omega
          have := drop h2
          omega
  | fetch _ ih =>
      cases h with
      | cons hs ht =>
          have h1 := ih ht
          have h2 := own_step hs
          have eq : ∀ {x y}, LocalStep .retrieve x y → y.available = x.available := by
            intro x y hy
            cases hy
            simp only [Stock.available]
            omega
          exact h1.trans (eq h2)

theorem step_or_retrieve (h : 0 < amount s i) :
    ∃ as t, Menu i as 1 ∧ Execution s as t := by
  unfold amount at h
  generalize hs : s.stock i = b at h
  obtain ⟨r,f,q,c,e,k⟩ := b
  cases f with
  | succ f =>
      obtain ⟨u,hu,_⟩ := lift_step (s := s) (i := i)
        (hs.symm ▸ LocalStep.consume r f q c e k)
      exact ⟨_,u,.take .stop,.cons hu (.nil _)⟩
  | zero =>
      cases q with
      | zero => exact False.elim ((Nat.lt_irrefl _) h)
      | succ q =>
          obtain ⟨u,hu,he⟩ := lift_step (s := s) (i := i)
            (hs.symm ▸ LocalStep.retrieve r 0 q c e k)
          obtain ⟨v,hv,_⟩ := lift_step (s := u) (i := i)
            (he.symm ▸ LocalStep.consume r 0 q c e k)
          exact ⟨_,v,.fetch (.take .stop),.cons hu (.cons hv (.nil _))⟩

theorem menu_append {m : ℕ} {as bs : List Action} (h : Menu i as m) (g : Menu i bs n) :
    Menu i (as ++ bs) (m + n) := by
  induction h with
  | stop => simpa using g
  | take _ ih =>
      rw [Nat.succ_add]
      exact .take ih
  | fetch _ ih => exact .fetch ih

theorem run_append {u : PhysicalState} {as bs : List Action}
    (h : Execution s as t) (g : Execution t bs u) : Execution s (as ++ bs) u := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem possible : CanTake s i n ↔ n ≤ amount s i := by
  constructor
  · rintro ⟨as,t,hm,h⟩
    have := remaining hm h
    omega
  · intro h
    induction n generalizing s with
    | zero => exact ⟨[],s,.stop,.nil _⟩
    | succ n ih =>
        obtain ⟨as,t,hm,he⟩ := step_or_retrieve (s := s) (i := i) (by omega)
        have := remaining hm he
        obtain ⟨bs,u,gm,ge⟩ := ih (s := t) (by omega)
        exact ⟨_,u,Nat.add_comm 1 n ▸ menu_append hm gm,run_append he ge⟩

theorem greatest (s : PhysicalState) (i : Person) :
    IsGreatest {n | CanTake s i n} (amount s i) :=
  ⟨possible.mpr le_rfl, fun _ h => possible.mp h⟩

theorem same_options {u : PhysicalState} {j : Person} :
    (∀ n, CanTake s i n ↔ CanTake u j n) ↔ amount s i = amount u j := by
  simp only [possible]
  exact ⟨fun h => le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl), fun h _ => by rw [h]⟩

end RecognitionPhysics.Derivation.Economics.ConsumptionCapacity
