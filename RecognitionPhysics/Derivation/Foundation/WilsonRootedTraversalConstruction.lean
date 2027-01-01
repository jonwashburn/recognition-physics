import RecognitionPhysics.Derivation.Foundation.WilsonRootedAnimalEnumeration
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace RecognitionPhysics.Derivation
namespace Foundation

open Tree

universe u

theorem rootedConnectedSet_induced_connected {V : Type u} [Fintype V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) :
    (G.induce (s.1 : Set V)).Connected := by
  let H := G.induce (s.1 : Set V)
  have hreach : ∀ (x y : V) (hx : x ∈ s.1) (hy : y ∈ s.1),
      Relation.ReflTransGen
          (fun a b : V => a ∈ s.1 ∧ b ∈ s.1 ∧ G.Adj a b) x y →
        H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | head hxc hcy ih =>
        have hadj : H.Adj ⟨_, hxc.1⟩ ⟨_, hxc.2.1⟩ := by
          simpa [H] using hxc.2.2
        have hstep : H.Reachable ⟨_, hxc.1⟩ ⟨_, hxc.2.1⟩ :=
          ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
        exact hstep.trans (ih hxc.2.1)
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨root, s.2.1⟩⟩⟩
  intro x y
  let hx := x.property
  let hy := y.property
  have hrootx := hreach root x.1 s.2.1 hx (s.2.2.2 x.1 hx)
  have hrooty := hreach root y.1 s.2.1 hy (s.2.2.2 y.1 hy)
  exact hrootx.symm.trans hrooty

theorem rootedConnectedSet_exists_spanningTree {V : Type u} [Fintype V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) :
    ∃ T : SimpleGraph (s.1 : Set V), T ≤ G.induce (s.1 : Set V) ∧ T.IsTree := by
  letI : Finite (s.1 : Set V) := Finite.of_injective Subtype.val Subtype.val_injective
  exact (rootedConnectedSet_induced_connected s).exists_isTree_le

noncomputable def boundedNeighborPort {V : Type u} [Fintype V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ)
    (v : V) : {w : V // G.Adj v w} → Fin Δ := by
  letI : Fintype {w : V // G.Adj v w} := Fintype.ofFinite _
  exact fun w => Fin.castLE (hΔ v) ((Fintype.equivFin _) w)

theorem boundedNeighborPort_injective {V : Type u} [Fintype V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ)
    (v : V) : Function.Injective (boundedNeighborPort G hΔ v) := by
  classical
  intro a b hab
  letI : Fintype {w : V // G.Adj v w} := Fintype.ofFinite _
  apply (Fintype.equivFin {w : V // G.Adj v w}).injective
  exact Fin.castLE_injective (hΔ v) hab

theorem rootedTree_edge_distance_cases {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v w : W) (hadj : T.Adj v w) :
    T.dist root v = T.dist root w + 1 ∨
      T.dist root w = T.dist root v + 1 := by
  exact hT.dist_eq_dist_add_one_of_adj root hadj

structure NativeRootedTraversalConstruction (V : Type u) [Fintype V]
    (G : SimpleGraph V) (root : V) (Δ n : ℕ) where
  degree_bound : ∀ v : V, adjacencyDegree G v ≤ Δ
  spanning_tree : ∀ s : RootedConnectedSet V G root n,
    ∃ T : SimpleGraph (s.1 : Set V), T ≤ G.induce (s.1 : Set V) ∧ T.IsTree
  code : RootedConnectedSet V G root n → TraversalCode Δ n
  code_injective : Function.Injective code

def nativeRootedTraversalConstruction_to_encoding
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {Δ n : ℕ}
    (c : NativeRootedTraversalConstruction V G root Δ n) :
    RootedTraversalEncoding V G root Δ n :=
  { degree_le := c.degree_bound
    code := c.code
    injective_code := c.code_injective }

end Foundation
end RecognitionPhysics.Derivation
