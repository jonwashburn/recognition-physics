import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SetTheoryParse

open FormalSystem

def Mem (i n : ℕ) : Prop := Nat.testBit n i = true

theorem ext_iff (m n : ℕ) : m = n ↔ ∀ i, (Mem i m ↔ Mem i n) := by
  refine ⟨fun h i => by rw [h], fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  have hi := h i
  cases hm : Nat.testBit m i <;> cases hn : Nat.testBit n i <;> simp_all [Mem]

theorem not_mem_empty (i : ℕ) : ¬ Mem i 0 := by
  simp [Mem]

theorem mem_one_iff (i : ℕ) : Mem i 1 ↔ i = 0 := by
  cases i with
  | zero => exact iff_of_true (by show Nat.testBit 1 0 = true; decide) rfl
  | succ j =>
      refine iff_of_false ?_ (Nat.succ_ne_zero j)
      have h2 : (1 : ℕ) / 2 = 0 := by decide
      simp [Mem, Nat.testBit_succ, h2]

def hfSystem : FormalSystem where
  Token := ℕ
  Expr := ℕ
  distinguishes := fun a b => a ≠ b
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => 0
    | Side.right => 1
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem distinguishes_iff_extensional (a b : ℕ) :
    hfSystem.distinguishes a b ↔ ∃ i, ¬ (Mem i a ↔ Mem i b) := by
  show a ≠ b ↔ ∃ i, ¬ (Mem i a ↔ Mem i b)
  rw [ne_eq, ext_iff a b]
  push_neg
  rfl

theorem hfSystem_expressive : hfSystem.Expressive := by
  show (0 : ℕ) ≠ 1
  decide

theorem hfSystem_embeds_delta : Nonempty (PRCEmbeddingInto hfSystem) :=
  FormalSystemEmbeddingTarget_proved hfSystem hfSystem_expressive

theorem hfSystem_exprReflexive : DistinctionDichotomy.ExprReflexive hfSystem :=
  fun n => Nat.le_refl n

theorem hfSystem_not_degenerate : ¬ DistinctionDichotomy.Degenerate hfSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta hfSystem hfSystem_embeds_delta

theorem hf_set_theory_realizes_delta :
    (∀ m n : ℕ, m = n ↔ ∀ i, (Mem i m ↔ Mem i n))
      ∧ (∀ i, ¬ Mem i 0)
      ∧ (∀ i, Mem i 1 ↔ i = 0)
      ∧ (∀ a b : ℕ, hfSystem.distinguishes a b ↔ ∃ i, ¬ (Mem i a ↔ Mem i b))
      ∧ Nonempty (PRCEmbeddingInto hfSystem) :=
  ⟨ext_iff, not_mem_empty, mem_one_iff, distinguishes_iff_extensional,
    hfSystem_embeds_delta⟩

end SetTheoryParse
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
