import RecognitionPhysics.Derivation.Economics.SharedResource

/-!
# Which allocations are attainable?

Here a transfer is a permitted physical action in the given model. It
can be initiated by the donor. No assumption about actual consent enters
the set of possible executions.
-/

namespace RecognitionPhysics.Derivation.Economics.Attainable

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ConsumptionCapacity SharedResource

variable {s t : PhysicalState} {m n i j : ℕ}

theorem zero (s : PhysicalState) : Allocation s 0 0 :=
  ⟨[],s,.nil _,rfl,rfl⟩

theorem append {as} (h : Execution s as t)
    (ha : t.alice.consumed = s.alice.consumed + i)
    (hb : t.bob.consumed = s.bob.consumed + j) (g : Allocation t m n) :
    Allocation s (i + m) (j + n) := by
  obtain ⟨bs,u,hu,ha',hb'⟩ := g
  exact ⟨_,_,run_append h hu,by omega,by omega⟩

theorem alice_ready (h : 0 < s.alice.ready) :
    Allocation s 1 0 ∧ Allocation s 0 1 := by
  obtain ⟨⟨r,f,q,c,e,k⟩,⟨r',f',q',c',e',k'⟩⟩ := s
  cases f with
  | zero => exact False.elim ((Nat.lt_irrefl _) h)
  | succ f =>
      constructor
      · exact ⟨_,_,.cons (.alice _ (.consume r f q c e k)) (.nil _),rfl,rfl⟩
      · exact ⟨_,_,.cons (.toBob 0 r f q c e k _)
          (.cons (.bob _ (.consume r' f' q' c' e' k')) (.nil _)),rfl,rfl⟩

theorem bob_ready (h : 0 < s.bob.ready) :
    Allocation s 1 0 ∧ Allocation s 0 1 := by
  obtain ⟨⟨r,f,q,c,e,k⟩,⟨r',f',q',c',e',k'⟩⟩ := s
  cases f' with
  | zero => exact False.elim ((Nat.lt_irrefl _) h)
  | succ f' =>
      constructor
      · exact ⟨_,_,.cons (.toAlice 1 r' f' q' c' e' k' _)
          (.cons (.alice _ (.consume r f q c e k)) (.nil _)),rfl,rfl⟩
      · exact ⟨_,_,.cons (.bob _ (.consume r' f' q' c' e' k')) (.nil _),rfl,rfl⟩

theorem either_person (h : 0 < budget s) :
    Allocation s 1 0 ∧ Allocation s 0 1 := by
  obtain ⟨a,t,hs,hr,ha,hb⟩ := ready_somewhere h
  have ht : Allocation t 1 0 ∧ Allocation t 0 1 := hr.elim alice_ready bob_ready
  exact ⟨append (i := 0) (j := 0) (.cons hs (.nil _)) ha hb ht.1,
    append (i := 0) (j := 0) (.cons hs (.nil _)) ha hb ht.2⟩

theorem extend (h : Allocation s i j)
    (f : ∀ t, budget t + (i + j) = budget s → Allocation t m n) :
    Allocation s (i + m) (j + n) := by
  obtain ⟨as,t,ht,ha,hb⟩ := h
  have := conservation ht
  unfold spentUnits at this
  exact append ht ha hb (f t (by omega))

theorem attain (h : m + n ≤ budget s) : Allocation s m n := by
  induction m generalizing s with
  | zero =>
      induction n generalizing s with
      | zero => exact zero _
      | succ n ih =>
          have u := (either_person (s := s) (by omega)).2
          simpa only [Nat.one_add] using
            extend (m := 0) (n := n) u (fun t ht => ih (s := t) (by omega))
  | succ m ih =>
      have u := (either_person (s := s) (by omega)).1
      simpa only [Nat.one_add,Nat.zero_add] using
        extend (m := m) (n := n) u (fun t ht => ih (s := t) (by omega))

theorem exactly : Allocation s m n ↔ m + n ≤ budget s := ⟨upper_bound,attain⟩

theorem all_by_one (s : PhysicalState) :
    Allocation s (budget s) 0 ∧ Allocation s 0 (budget s) := by simp [exactly]

theorem all_material : Allocation s s.material 0 ↔
    s.alice.consumed = 0 ∧ s.bob.consumed = 0 ∧
    s.alice.raw ≤ s.alice.effort ∧ s.bob.raw ≤ s.bob.effort := by
  rw [exactly,material_split]
  simp only [spentUnits,blocked]
  omega

end RecognitionPhysics.Derivation.Economics.Attainable
