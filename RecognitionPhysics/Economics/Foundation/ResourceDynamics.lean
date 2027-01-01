import Mathlib

namespace RecognitionPhysics.Economics.Foundation.ResourceDynamics

abbrev Person := Fin 2

structure Stock where
  raw : ℕ
  ready : ℕ
  stored : ℕ
  consumed : ℕ
  effort : ℕ
  spent : ℕ
  deriving DecidableEq, Repr

def Stock.material (s : Stock) : ℕ :=
  2 * s.raw + s.ready + s.stored + s.consumed

def Stock.effortBudget (s : Stock) : ℕ := s.effort + s.spent

def Stock.available (s : Stock) : ℕ := s.ready + s.stored

inductive LocalAction
  | produce | store | retrieve | consume | wait
  deriving DecidableEq, Repr

inductive LocalStep : LocalAction → Stock → Stock → Prop
  | produce (r f s c e k : ℕ) :
      LocalStep .produce ⟨r + 1, f, s, c, e + 1, k⟩ ⟨r, f + 2, s, c, e, k + 1⟩
  | store (r f s c e k : ℕ) :
      LocalStep .store ⟨r, f + 1, s, c, e, k⟩ ⟨r, f, s + 1, c, e, k⟩
  | retrieve (r f s c e k : ℕ) :
      LocalStep .retrieve ⟨r, f, s + 1, c, e, k⟩ ⟨r, f + 1, s, c, e, k⟩
  | consume (r f s c e k : ℕ) :
      LocalStep .consume ⟨r, f + 1, s, c, e, k⟩ ⟨r, f, s, c + 1, e, k⟩
  | wait (s : Stock) : LocalStep .wait s s

theorem localStep_conserves {a : LocalAction} {s t : Stock} (h : LocalStep a s t) :
    t.material = s.material ∧ t.effortBudget = s.effortBudget := by
  cases h <;> constructor <;> dsimp only [Stock.material, Stock.effortBudget] <;> omega

theorem consume_requires_ready {s t : Stock} (h : LocalStep .consume s t) :
    0 < s.ready := by
  cases h
  exact Nat.zero_lt_succ _

theorem produce_requires_inputs {s t : Stock} (h : LocalStep .produce s t) :
    0 < s.raw ∧ 0 < s.effort := by
  cases h
  exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩

structure PhysicalState where
  alice : Stock
  bob : Stock
  deriving DecidableEq, Repr

def PhysicalState.stock (s : PhysicalState) (i : Person) : Stock :=
  if i = 0 then s.alice else s.bob

def PhysicalState.material (s : PhysicalState) : ℕ := s.alice.material + s.bob.material
def PhysicalState.effortBudget (s : PhysicalState) : ℕ :=
  s.alice.effortBudget + s.bob.effortBudget
def PhysicalState.available (s : PhysicalState) : ℕ := s.alice.available + s.bob.available

inductive Action
  | local (actor : Person) (action : LocalAction)
  | transfer (actor donor recipient : Person)
  deriving DecidableEq, Repr

def Action.actor : Action → Person
  | .local i _ => i
  | .transfer i _ _ => i

inductive PhysicalStep : Action → PhysicalState → PhysicalState → Prop
  | alice {a : LocalAction} {s t : Stock} (b : Stock) (h : LocalStep a s t) :
      PhysicalStep (.local 0 a) ⟨s, b⟩ ⟨t, b⟩
  | bob {a : LocalAction} {s t : Stock} (b : Stock) (h : LocalStep a s t) :
      PhysicalStep (.local 1 a) ⟨b, s⟩ ⟨b, t⟩
  | toBob (actor : Person) (r f s c e k : ℕ) (b : Stock) :
      PhysicalStep (.transfer actor 0 1)
        ⟨⟨r, f + 1, s, c, e, k⟩, b⟩
        ⟨⟨r, f, s, c, e, k⟩, { b with ready := b.ready + 1 }⟩
  | toAlice (actor : Person) (r f s c e k : ℕ) (a : Stock) :
      PhysicalStep (.transfer actor 1 0)
        ⟨a, ⟨r, f + 1, s, c, e, k⟩⟩
        ⟨{ a with ready := a.ready + 1 }, ⟨r, f, s, c, e, k⟩⟩

theorem physicalStep_conserves {a : Action} {s t : PhysicalState}
    (h : PhysicalStep a s t) :
    t.material = s.material ∧ t.effortBudget = s.effortBudget := by
  cases h with
  | alice b h =>
      obtain ⟨hm, he⟩ := localStep_conserves h
      exact ⟨congrArg (· + b.material) hm, congrArg (· + b.effortBudget) he⟩
  | bob b h =>
      obtain ⟨hm, he⟩ := localStep_conserves h
      exact ⟨congrArg (b.material + ·) hm, congrArg (b.effortBudget + ·) he⟩
  | toBob =>
      constructor <;> dsimp only [PhysicalState.material, PhysicalState.effortBudget,
        Stock.material, Stock.effortBudget] <;> omega
  | toAlice =>
      constructor <;> dsimp only [PhysicalState.material, PhysicalState.effortBudget,
        Stock.material, Stock.effortBudget] <;> omega

inductive Execution : PhysicalState → List Action → PhysicalState → Prop
  | nil (s : PhysicalState) : Execution s [] s
  | cons {s t u : PhysicalState} {a : Action} {as : List Action}
      (step : PhysicalStep a s t) (rest : Execution t as u) : Execution s (a :: as) u

theorem execution_conserves {s t : PhysicalState} {as : List Action}
    (h : Execution s as t) :
    t.material = s.material ∧ t.effortBudget = s.effortBudget := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ ih =>
      obtain ⟨hm, he⟩ := physicalStep_conserves hs
      exact ⟨ih.1.trans hm, ih.2.trans he⟩

theorem available_le_material (s : PhysicalState) : s.available ≤ s.material := by
  simp only [PhysicalState.available, PhysicalState.material,
    Stock.available, Stock.material]
  omega

theorem no_material_from_execution {s t : PhysicalState} {as : List Action}
    (h : Execution s as t) : t.available ≤ s.material := by
  rw [← (execution_conserves h).1]
  exact available_le_material t

def initial : PhysicalState := ⟨⟨1, 0, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩⟩
def produced : PhysicalState := ⟨⟨0, 2, 0, 0, 0, 1⟩, initial.bob⟩
def stored : PhysicalState := ⟨⟨0, 1, 1, 0, 0, 1⟩, initial.bob⟩
def transferred : PhysicalState := ⟨⟨0, 0, 1, 0, 0, 1⟩, ⟨0, 2, 0, 0, 0, 0⟩⟩
def bobConsumed : PhysicalState := ⟨transferred.alice, ⟨0, 1, 0, 1, 0, 0⟩⟩
def retrieved : PhysicalState := ⟨⟨0, 1, 0, 0, 0, 1⟩, bobConsumed.bob⟩
def finished : PhysicalState := ⟨⟨0, 0, 0, 1, 0, 1⟩, bobConsumed.bob⟩

theorem production_step : PhysicalStep (.local 0 .produce) initial produced :=
  .alice _ (.produce 0 0 0 0 0 0)
theorem storage_step : PhysicalStep (.local 0 .store) produced stored :=
  .alice _ (.store 0 1 0 0 0 1)
theorem transfer_step : PhysicalStep (.transfer 0 0 1) stored transferred :=
  .toBob 0 0 0 1 0 0 1 _
theorem consumption_step : PhysicalStep (.local 1 .consume) transferred bobConsumed :=
  .bob _ (.consume 0 1 0 0 0 0)
theorem retrieval_step : PhysicalStep (.local 0 .retrieve) bobConsumed retrieved :=
  .alice _ (.retrieve 0 0 0 0 0 1)
theorem alice_consumption_step : PhysicalStep (.local 0 .consume) retrieved finished :=
  .alice _ (.consume 0 0 0 0 0 1)

def completeActions : List Action :=
  [.local 0 .produce, .local 0 .store, .transfer 0 0 1,
   .local 1 .consume, .local 0 .retrieve, .local 0 .consume]

theorem complete_execution : Execution initial completeActions finished :=
  .cons production_step (.cons storage_step (.cons transfer_step
    (.cons consumption_step (.cons retrieval_step (.cons alice_consumption_step (.nil _))))))

theorem complete_execution_budget :
    initial.material = 3 ∧ finished.material = 3 ∧
    finished.alice.consumed = 1 ∧ finished.bob.consumed = 1 ∧
    finished.bob.ready = 1 ∧ finished.effortBudget = initial.effortBudget := by
  decide

def appropriated : PhysicalState := ⟨⟨0, 3, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

theorem appropriation_step : PhysicalStep (.transfer 0 1 0) produced appropriated :=
  .toAlice 0 0 0 0 0 0 0 _

theorem aggregate_gain_individual_loss :
    Execution initial [.local 0 .produce, .transfer 0 1 0] appropriated ∧
    initial.available < appropriated.available ∧
    appropriated.bob.available < initial.bob.available := by
  exact ⟨.cons production_step (.cons appropriation_step (.nil _)), by decide, by decide⟩

theorem different_consumption_possibilities :
    (∃ t, PhysicalStep (.local 0 .consume) produced t) ∧
    ¬ (∃ t, PhysicalStep (.local 0 .consume) initial t) := by
  constructor
  · exact ⟨⟨⟨0, 1, 0, 1, 0, 1⟩, initial.bob⟩, .alice _ (.consume 0 1 0 0 0 1)⟩
  · rintro ⟨t, h⟩
    cases h with
    | alice b h =>
        have hn := consume_requires_ready h
        norm_num [initial] at hn

end RecognitionPhysics.Economics.Foundation.ResourceDynamics
