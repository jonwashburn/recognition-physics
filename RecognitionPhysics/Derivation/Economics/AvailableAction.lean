import RecognitionPhysics.Derivation.Economics.OpportunityLedger

/-!
# When is an action available?

A local action can require a ready unit, a stored unit, or the pair of
inputs for production. A transfer requires distinct ends and a ready unit
at the donor. These conditions can be read from the six bond multipliers.
The actor on a transfer need not be its donor in the physical model.
-/

namespace RecognitionPhysics.Derivation.Economics.AvailableAction

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Harm
open ResourceTests SixReadings OpportunityLedger ConsumptionCapacity

def needs (p : Fin 3 → Prop) : LocalAction → Prop
  | .consume | .store => p 0
  | .retrieve => p 1
  | .produce => p 2
  | .wait => True

def Enabled (p : Person → Fin 3 → Prop) : Action → Prop
  | .local i a => needs (p i) a
  | .transfer _ i j => i ≠ j ∧ p i 0

def unit (c : Standard) (l : BondLedger) (k : Fin 6) : Prop :=
  c.offset k / (c.offset k + c.need k) < l.mult k.val

def accepts (c : Standard) (l : BondLedger) : Action → Prop :=
  Enabled (fun i j => unit c l (pair.symm (i,j)))

variable {x : Stock} {a : Action} {s t : PhysicalState}

theorem local_possible (a : LocalAction) :
    (∃ y, LocalStep a x y) ↔ needs (fun j => 0 < entry x j) a := by
  constructor
  · rintro ⟨y,hy⟩
    cases hy
    · change 0 < min (_ + 1) (_ + 1 : ℕ)
      omega
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · exact True.intro
  · intro h
    cases a with
    | consume => exact starts .serve h
    | retrieve => exact starts .fetch h
    | produce => exact starts .make h
    | wait => exact ⟨_,.wait x⟩
    | store =>
        obtain ⟨r,f,q,c,e,k⟩ := x
        cases f with
        | zero => exact False.elim ((Nat.lt_irrefl _) h)
        | succ f => exact ⟨_,.store r f q c e k⟩

theorem available : (∃ t, PhysicalStep a s t) ↔
    Enabled (fun i j => 0 < entry (s.stock i) j) a := by
  constructor
  · rintro ⟨t,h⟩
    cases h with
    | alice _ h => exact (local_possible _).mp ⟨_,h⟩
    | bob _ h => exact (local_possible _).mp ⟨_,h⟩
    | toAlice => exact ⟨by decide,Nat.succ_pos _⟩
    | toBob => exact ⟨by decide,Nat.succ_pos _⟩
  · intro h
    cases a with
    | «local» i a =>
        obtain ⟨y,hy⟩ := (local_possible (x := s.stock i) a).mpr h
        obtain ⟨t,ht,_⟩ := lift_step hy
        exact ⟨t,ht⟩
    | transfer who i j =>
        obtain ⟨hn,hf⟩ := h
        obtain ⟨⟨r,f,q,c,e,k⟩,⟨r',f',q',c',e',k'⟩⟩ := s
        fin_cases i <;> fin_cases j
        · exact False.elim (hn rfl)
        · cases f with
          | zero => exact False.elim ((Nat.lt_irrefl _) hf)
          | succ f => exact ⟨_,.toBob who r f q c e k _⟩
        · cases f' with
          | zero => exact False.elim ((Nat.lt_irrefl _) hf)
          | succ f' => exact ⟨_,.toAlice who r' f' q' c' e' k' _⟩
        · exact False.elim (hn rfl)

theorem unit_iff (c : Standard) (s : PhysicalState) (i : Person) (j : Fin 3) :
    unit c (book c s) (pair.symm (i,j)) ↔ 0 < entry (s.stock i) j := by
  let k := pair.symm (i,j)
  change c.offset k / (c.offset k + c.need k) < values c s k ↔ _
  have := c.pos k
  rw [formula,div_lt_div_iff_of_pos_right (by positivity),lt_add_iff_pos_right]
  rw [Nat.cast_pos]
  exact iff_of_eq (congrArg (0 < ·) (read s i j))

theorem accept_iff (c : Standard) :
    accepts c (book c s) a ↔ ∃ t, PhysicalStep a s t := by
  rw [available]
  have h : (fun i j => unit c (book c s) (pair.symm (i,j))) =
      (fun i j => 0 < entry (s.stock i) j) := by
    funext i j
    exact propext (unit_iff c s i j)
  rw [accepts,h]

end RecognitionPhysics.Derivation.Economics.AvailableAction
