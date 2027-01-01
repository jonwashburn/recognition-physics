import Mathlib.SetTheory.ZFC.Basic
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

/-!
# A distinction in the set universe

The example uses the set universe provided by Mathlib. It distinguishes
the empty set and its singleton and considers the set of finite ordinals.
These are statements inside a model. They do not reconstruct all the
axioms of set theory from the pair of endpoints.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace FullZFCParse

open FormalSystem

abbrev ZF := ZFSet.{0}

theorem empty_ne_singleton : (∅ : ZF) ≠ ({∅} : ZF) := by
  intro h
  have h1 : (∅ : ZF) ∈ ({∅} : ZF) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at h1
  exact ZFSet.notMem_empty ∅ h1

theorem empty_distinct_singleton_extensionally :
    ∃ z : ZF, ¬ (z ∈ (∅ : ZF) ↔ z ∈ ({∅} : ZF)) := by
  refine ⟨∅, ?_⟩
  intro h
  exact ZFSet.notMem_empty ∅ (h.mpr (ZFSet.mem_singleton.mpr rfl))

theorem infinity_modeled :
    (∅ : ZF) ∈ ZFSet.omega ∧ ∀ n, n ∈ ZFSet.omega → insert n n ∈ ZFSet.omega :=
  ⟨ZFSet.omega_zero, fun _ h => ZFSet.omega_succ h⟩

theorem omega_ne_empty : ZFSet.omega ≠ (∅ : ZF) := by
  intro h
  have hz : (∅ : ZF) ∈ ZFSet.omega := ZFSet.omega_zero
  rw [h] at hz
  exact ZFSet.notMem_empty ∅ hz

noncomputable def zfWitness : Bool → ZF
  | false => ∅
  | true => {∅}

theorem zfWitness_injective : Function.Injective zfWitness := by
  intro a b h
  cases a <;> cases b <;> simp only [zfWitness] at h <;>
    first
      | rfl
      | exact absurd h empty_ne_singleton
      | exact absurd h.symm empty_ne_singleton

noncomputable def zfSystem : FormalSystem where
  Token := Bool
  Expr := ℕ
  distinguishes := fun a b => ∃ z : ZF, ¬ (z ∈ zfWitness a ↔ z ∈ zfWitness b)
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => false
    | Side.right => true
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem distinguishes_iff_ne (a b : Bool) :
    zfSystem.distinguishes a b ↔ zfWitness a ≠ zfWitness b := by
  show (∃ z : ZF, ¬ (z ∈ zfWitness a ↔ z ∈ zfWitness b)) ↔ zfWitness a ≠ zfWitness b
  rw [ne_eq, ZFSet.ext_iff, not_forall]

theorem zfSystem_expressive : zfSystem.Expressive := by
  show ∃ z : ZF, ¬ (z ∈ (∅ : ZF) ↔ z ∈ ({∅} : ZF))
  exact empty_distinct_singleton_extensionally

theorem zfSystem_embeds_delta : Nonempty (PRCEmbeddingInto zfSystem) :=
  FormalSystemEmbeddingTarget_proved zfSystem zfSystem_expressive

theorem zfSystem_exprReflexive : DistinctionDichotomy.ExprReflexive zfSystem :=
  fun n => Nat.le_refl n

theorem zfSystem_not_degenerate : ¬ DistinctionDichotomy.Degenerate zfSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta zfSystem zfSystem_embeds_delta

theorem full_zfc_realizes_delta :
    (∀ a b : ZF, a = b ↔ ∀ z, z ∈ a ↔ z ∈ b)
      ∧ ((∅ : ZF) ≠ ({∅} : ZF))
      ∧ (∀ a b : Bool, zfSystem.distinguishes a b ↔ zfWitness a ≠ zfWitness b)
      ∧ ((∅ : ZF) ∈ ZFSet.omega ∧ ∀ n, n ∈ ZFSet.omega → insert n n ∈ ZFSet.omega)
      ∧ Nonempty (PRCEmbeddingInto zfSystem) :=
  ⟨fun _ _ => ZFSet.ext_iff, empty_ne_singleton, distinguishes_iff_ne,
    infinity_modeled, zfSystem_embeds_delta⟩

end FullZFCParse
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
