import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace RecognitionPhysics.Derivation
namespace Foundation

open scoped BigOperators
open Tree

universe u

def RootedConnectedSet (V : Type u) [Fintype V] (G : SimpleGraph V)
    (root : V) (n : ℕ) : Type u :=
  {s : Finset V //
    root ∈ s ∧ s.card = n ∧
      ∀ v, v ∈ s →
        Relation.ReflTransGen
          (fun x y : V => x ∈ s ∧ y ∈ s ∧ G.Adj x y) root v}

def TraversalShape (k : ℕ) : Type :=
  {t : Tree Unit // t ∈ Tree.treesOfNumNodesEq k}

noncomputable instance traversalShapeFintype (k : ℕ) : Fintype (TraversalShape k) :=
  Fintype.ofFinset (Tree.treesOfNumNodesEq k) (by intro x; rfl)

def TraversalCode (Δ n : ℕ) : Type 1 :=
  ULift (TraversalShape (n - 1)) × (Fin (n - 1) → Fin Δ)

noncomputable instance traversalCodeFintype (Δ n : ℕ) :
    Fintype (TraversalCode Δ n) := by
  dsimp [TraversalCode]
  infer_instance

noncomputable def adjacencyDegree {V : Type u} [Fintype V] (G : SimpleGraph V)
    (v : V) : ℕ :=
  @Fintype.card {w : V // G.Adj v w} (Fintype.ofFinite _)

noncomputable instance rootedConnectedSetFintype (V : Type u) [Fintype V]
    (G : SimpleGraph V) (root : V) (n : ℕ) :
    Fintype (RootedConnectedSet V G root n) := by
  letI : Finite (Finset V) := Finite.of_fintype _
  letI : Finite (RootedConnectedSet V G root n) :=
    Finite.of_injective (fun s => s.1) Subtype.val_injective
  exact Fintype.ofFinite _

structure RootedTraversalEncoding (V : Type u) [Fintype V] (G : SimpleGraph V)
    (root : V) (Δ n : ℕ) where
  degree_le : ∀ v : V, adjacencyDegree G v ≤ Δ
  code : RootedConnectedSet V G root n → TraversalCode Δ n
  injective_code : Function.Injective code

theorem card_traversalShape (k : ℕ) :
    Fintype.card (TraversalShape k) = catalan k := by
  classical
  change Fintype.card {t : Tree Unit // t ∈ Tree.treesOfNumNodesEq k} = _
  rw [Fintype.card_coe, Tree.treesOfNumNodesEq_card_eq_catalan]

theorem card_traversalCode (Δ n : ℕ) :
      Fintype.card (TraversalCode Δ n) =
      catalan (n - 1) * Δ ^ (n - 1) := by
  classical
  simp only [TraversalCode, Fintype.card_prod, Fintype.card_ulift,
    card_traversalShape, Fintype.card_fun, Fintype.card_fin]

theorem catalan_le_four_pow (k : ℕ) :
    catalan k ≤ 4 ^ k := by
  classical
  rw [catalan_eq_centralBinom_div]
  have hchoose : Nat.centralBinom k ≤ 2 ^ (2 * k) := by
    simpa [Nat.centralBinom] using (Nat.choose_le_two_pow (2 * k) k)
  have hdiv : Nat.centralBinom k / (k + 1) ≤ Nat.centralBinom k :=
    Nat.div_le_self _ _
  calc
    Nat.centralBinom k / (k + 1) ≤ Nat.centralBinom k := hdiv
    _ ≤ 2 ^ (2 * k) := hchoose
    _ = 4 ^ k := by
      calc
        2 ^ (2 * k) = (2 ^ k) ^ 2 := pow_mul' 2 2 k
        _ = (2 ^ 2) ^ k := by
          rw [← pow_mul' 2 2 k, ← pow_mul 2 2 k]
        _ = 4 ^ k := by norm_num

theorem card_traversalCode_le (Δ n : ℕ) :
    Fintype.card (TraversalCode Δ n) ≤ (4 * Δ) ^ (n - 1) := by
  classical
  rw [card_traversalCode]
  calc
    catalan (n - 1) * Δ ^ (n - 1) ≤
        4 ^ (n - 1) * Δ ^ (n - 1) := by
          gcongr
          exact catalan_le_four_pow (n - 1)
    _ = (4 * Δ) ^ (n - 1) := by rw [Nat.mul_pow]

theorem card_rootedConnectedSet_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {root : V} {Δ n : ℕ}
    (enc : RootedTraversalEncoding V G root Δ n) :
    Fintype.card (RootedConnectedSet V G root n) ≤ (4 * Δ) ^ (n - 1) := by
  classical
  exact (Fintype.card_le_of_injective enc.code enc.injective_code).trans
    (card_traversalCode_le Δ n)

theorem card_rootedConnectedSet_le_degree14
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {n : ℕ}
    (enc : RootedTraversalEncoding V G root 14 n) :
    Fintype.card (RootedConnectedSet V G root n) ≤ 56 ^ (n - 1) := by
  simpa using card_rootedConnectedSet_le enc

theorem card_rootedConnectedSet_le_degree20
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {n : ℕ}
    (enc : RootedTraversalEncoding V G root 20 n) :
    Fintype.card (RootedConnectedSet V G root n) ≤ 80 ^ (n - 1) := by
  simpa using card_rootedConnectedSet_le enc

structure WilsonDegree14GeometrySpec (V : Type*) [Fintype V]
    (G : SimpleGraph V) where
  degree_bound : ∀ v : V, adjacencyDegree G v ≤ 14
  rooted_traversal : ∀ (root : V) (n : ℕ),
    RootedTraversalEncoding V G root 14 n

structure WilsonDegree20GeometrySpec (V : Type*) [Fintype V]
    (G : SimpleGraph V) where
  degree_bound : ∀ v : V, adjacencyDegree G v ≤ 20
  rooted_traversal : ∀ (root : V) (n : ℕ),
    RootedTraversalEncoding V G root 20 n

end Foundation
end RecognitionPhysics.Derivation
