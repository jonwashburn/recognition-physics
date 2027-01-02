import RecognitionPhysics.Derivation.Economics.ConsumptionCapacity

/-!
# What can be learned from feasible action lists?

Three local actions can be repeated until a resource runs out. No state
observation after an action is required. The test is whether the entire
specified list can be carried out. These three families of local lists
will suffice even when the other available actions include transfers.
-/

namespace RecognitionPhysics.Derivation.Economics.ResourceTests

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ConsumptionCapacity

def Feasible (s : PhysicalState) (as : List Action) : Prop :=
  ∃ t, Execution s as t

inductive Test
  | serve
  | fetch
  | make

def operation : Test → LocalAction
  | .serve => .consume
  | .fetch => .retrieve
  | .make => .produce

def count (x : Stock) : Test → ℕ
  | .serve => x.ready
  | .fetch => x.stored
  | .make => min x.raw x.effort

def Same (x y : Stock) : Prop := ∀ j, count x j = count y j

def Agree (s t : PhysicalState) : Prop :=
  Same s.alice t.alice ∧ Same s.bob t.bob

variable {x y : Stock} {i : Person} {s t : PhysicalState}

theorem same_iff : Same x y ↔
    x.ready = y.ready ∧ x.stored = y.stored ∧ min x.raw x.effort = min y.raw y.effort := by
  constructor
  · intro h
    exact ⟨h .serve,h .fetch,h .make⟩
  · rintro ⟨hf,hs,hr⟩ j
    cases j
    · exact hf
    · exact hs
    · exact hr

theorem agree_iff : Agree s t ↔ ∀ i, Same (s.stock i) (t.stock i) := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0,h 1⟩

theorem one_less (j : Test) (h : LocalStep (operation j) x y) :
    count y j + 1 = count x j := by
  cases j <;> cases h <;> simp only [count]
  omega

theorem starts (j : Test) (h : 0 < count x j) :
    ∃ y, LocalStep (operation j) x y := by
  obtain ⟨r,f,q,c,e,k⟩ := x
  cases j with
  | serve =>
      cases f with
      | zero => exact False.elim ((Nat.lt_irrefl _) h)
      | succ f => exact ⟨_,.consume r f q c e k⟩
  | fetch =>
      cases q with
      | zero => exact False.elim ((Nat.lt_irrefl _) h)
      | succ q => exact ⟨_,.retrieve r f q c e k⟩
  | make =>
      simp only [count] at h
      cases r with
      | zero => omega
      | succ r =>
          cases e with
          | zero => omega
          | succ e => exact ⟨_,.produce r f q c e k⟩

theorem repeated (i : Person) (j : Test) (n : ℕ) :
    Feasible s (List.replicate n (.local i (operation j))) ↔ n ≤ count (s.stock i) j := by
  induction n generalizing s with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨s, .nil s⟩⟩
  | succ n ih =>
      rw [List.replicate_succ]
      constructor
      · rintro ⟨u,h⟩
        cases h with
        | cons ha hr =>
            have h1 := (ih.mp ⟨u,hr⟩)
            have h2 := one_less j (own_step ha)
            omega
      · intro h
        obtain ⟨b,hb⟩ := starts j (x := s.stock i) (by omega)
        obtain ⟨v,hv,he⟩ := lift_step hb
        have := one_less j hb
        obtain ⟨u,hu⟩ := (ih (s := v)).mpr (by rw [he]; omega)
        exact ⟨u,.cons hv hu⟩

theorem necessary (h : ∀ as, Feasible s as → Feasible t as) (i : Person) (j : Test) :
    count (s.stock i) j ≤ count (t.stock i) j :=
  (repeated i j _).mp (h _ ((repeated i j _).mpr le_rfl))

theorem recover (h : ∀ as, Feasible s as ↔ Feasible t as) : Agree s t :=
  agree_iff.mpr fun i j => le_antisymm
    (necessary (fun as => (h as).mp) i j) (necessary (fun as => (h as).mpr) i j)

end RecognitionPhysics.Derivation.Economics.ResourceTests
