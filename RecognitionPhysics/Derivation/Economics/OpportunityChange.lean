import RecognitionPhysics.Derivation.Economics.OpportunityLedger

/-!
# The change in each opportunity

Each feasible action changes the six counts by a signed vector determined
by that action. A production contributes two ready units and consumes one
pair of inputs. Transfers move one ready unit irrespective of the actor.
-/

namespace RecognitionPhysics.Derivation.Economics.OpportunityChange

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open SixReadings

def change (a : LocalAction) (j : Fin 3) : ℤ :=
  match a with
  | .produce => if j = 0 then 2 else if j = 1 then 0 else -1
  | .store => if j = 0 then -1 else if j = 1 then 1 else 0
  | .retrieve => if j = 0 then 1 else if j = 1 then -1 else 0
  | .consume => if j = 0 then -1 else 0
  | .wait => 0

def net (a : Action) (i : Person) (j : Fin 3) : ℤ :=
  match a with
  | .local k op => if i = k then change op j else 0
  | .transfer _ k l =>
      if j = 0 then (if i = l then 1 else 0) - (if i = k then 1 else 0) else 0

def shift (a : Action) (e : Fin 6) : ℤ := net a (pair e).1 (pair e).2

variable {s t : PhysicalState} {x y : Stock} {a : Action}

theorem changed {op} (h : LocalStep op x y) (j : Fin 3) :
    (entry y j : ℤ) = entry x j + change op j := by
  cases h <;> fin_cases j <;> simp [change,entry]

theorem change_at (h : PhysicalStep a s t) (i : Person) (j : Fin 3) :
    (entry (t.stock i) j : ℤ) = entry (s.stock i) j + net a i j := by
  cases h with
  | alice b hx =>
      fin_cases i
      · exact changed hx j
      · simp [PhysicalState.stock,net]
  | bob b hy =>
      fin_cases i
      · simp [PhysicalState.stock,net]
      · exact changed hy j
  | toAlice => fin_cases i <;> fin_cases j <;> simp [PhysicalState.stock,entry,net]
  | toBob => fin_cases i <;> fin_cases j <;> simp [PhysicalState.stock,entry,net]

theorem step (h : PhysicalStep a s t) (e : Fin 6) :
    (counts t e : ℤ) = counts s e + shift a e :=
  change_at h (pair e).1 (pair e).2

theorem sum {as : List Action} (h : Execution s as t) (e : Fin 6) :
    (counts t e : ℤ) = counts s e + (as.map (fun a => shift a e)).sum := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,step hx,add_assoc]

end RecognitionPhysics.Derivation.Economics.OpportunityChange
