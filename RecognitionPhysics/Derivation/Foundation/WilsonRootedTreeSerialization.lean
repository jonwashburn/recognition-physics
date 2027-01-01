import RecognitionPhysics.Derivation.Foundation.WilsonRootedTraversalConstruction
import Mathlib.Data.Finset.Sort

namespace RecognitionPhysics.Derivation
namespace Foundation

open Tree

universe u

def rootedTreeParentPredicate {W : Type u} (T : SimpleGraph W)
    (root v w : W) : Prop :=
  T.Adj w v ∧ T.dist root w + 1 = T.dist root v

theorem rootedTree_parent_exists {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v : W) (hv : v ≠ root) :
    ∃ w, rootedTreeParentPredicate T root v w := by
  obtain ⟨p, hp, hplen⟩ := hT.isConnected.exists_path_of_dist root v
  have hdist : 0 < T.dist root v := by
    apply Nat.pos_of_ne_zero
    intro hz
    have heq := (hT.isConnected.dist_eq_zero_iff).mp hz
    exact hv heq.symm
  have hp_nil : ¬p.Nil := by
    simpa [SimpleGraph.Walk.nil_iff_length_eq, hplen] using hdist.ne'
  let w := p.penultimate
  have hadj : T.Adj w v := by
    exact p.adj_penultimate hp_nil
  have hdist_lt : T.dist root w < T.dist root v := by
    have hle : T.dist root w ≤ p.dropLast.length := SimpleGraph.dist_le p.dropLast
    have hdrop : p.dropLast.length = p.length - 1 := by
      simp [SimpleGraph.Walk.dropLast, SimpleGraph.Walk.take_length]
    calc
      T.dist root w ≤ p.dropLast.length := hle
      _ = p.length - 1 := hdrop
      _ < p.length := by omega
      _ = T.dist root v := hplen
  rcases rootedTree_edge_distance_cases hT root w v hadj with hbad | hgood
  · omega
  · exact ⟨w, hadj, hgood.symm⟩

theorem rootedTree_parent_unique {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v w₁ w₂ : W)
    (h₁ : rootedTreeParentPredicate T root v w₁)
    (h₂ : rootedTreeParentPredicate T root v w₂) :
    w₁ = w₂ := by
  obtain ⟨p₁, hp₁, hlen₁⟩ := hT.isConnected.exists_path_of_dist root w₁
  obtain ⟨p₂, hp₂, hlen₂⟩ := hT.isConnected.exists_path_of_dist root w₂
  let q₁ := p₁.concat h₁.1
  let q₂ := p₂.concat h₂.1
  have hq₁ : q₁.length = T.dist root v := by
    simp [q₁, SimpleGraph.Walk.length_concat, hlen₁, h₁.2]
  have hq₂ : q₂.length = T.dist root v := by
    simp [q₂, SimpleGraph.Walk.length_concat, hlen₂, h₂.2]
  have hpath₁ : q₁.IsPath := q₁.isPath_of_length_eq_dist hq₁
  have hpath₂ : q₂.IsPath := q₂.isPath_of_length_eq_dist hq₂
  have hqeq : q₁ = q₂ := by
    exact congrArg Subtype.val (hT.IsAcyclic.path_unique ⟨q₁, hpath₁⟩ ⟨q₂, hpath₂⟩)
  have hpen := congrArg SimpleGraph.Walk.penultimate hqeq
  simpa [q₁, q₂] using hpen

noncomputable def rootedTreeParent {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v : W) (hv : v ≠ root) : W :=
  Classical.choose (rootedTree_parent_exists hT root v hv)

theorem rootedTreeParent_spec {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v : W) (hv : v ≠ root) :
    rootedTreeParentPredicate T root v (rootedTreeParent hT root v hv) := by
  exact Classical.choose_spec (rootedTree_parent_exists hT root v hv)

theorem rootedTreeParent_eq_of_predicate {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v w : W) (hv : v ≠ root)
    (hw : rootedTreeParentPredicate T root v w) :
    rootedTreeParent hT root v hv = w := by
  exact rootedTree_parent_unique hT root v _ _
    (rootedTreeParent_spec hT root v hv) hw

theorem rootedTreeParent_distance_lt {W : Type u} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v : W) (hv : v ≠ root) :
    T.dist root (rootedTreeParent hT root v hv) < T.dist root v := by
  have hspec := rootedTreeParent_spec hT root v hv
  calc
    T.dist root (rootedTreeParent hT root v hv) <
        T.dist root (rootedTreeParent hT root v hv) + 1 :=
      Nat.lt_succ_self _
    _ = T.dist root v := hspec.2

noncomputable def rootedTreeChildren {W : Type u} [Fintype W]
    (T : SimpleGraph W) (root v : W) : Finset W :=
  by
    classical
    exact Finset.univ.filter (fun w => rootedTreeParentPredicate T root w v)

theorem rootedTreeChildAdj {W : Type u} [Fintype W]
    {T : SimpleGraph W} {root v w : W}
    (hw : w ∈ rootedTreeChildren T root v) : T.Adj v w := by
  classical
  have hw' : w ∈ Finset.univ.filter
      (fun z => rootedTreeParentPredicate T root z v) := by
    simpa [rootedTreeChildren] using hw
  exact (Finset.mem_filter.mp hw').2.1

noncomputable def rootedTreeChildList {W : Type u} [Fintype W]
    (T : SimpleGraph W) {Δ : ℕ} (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) : List W := by
  classical
  let children := rootedTreeChildren T root v
  let α := {w // w ∈ children}
  let port : α → Fin Δ := fun a =>
    boundedNeighborPort T hΔ v ⟨a.1, rootedTreeChildAdj a.2⟩
  let r : α → α → Prop := fun a b => port a ≤ port b
  letI : DecidableRel r := inferInstance
  letI : IsTrans α r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  letI : IsAntisymm α r := ⟨fun a b hab hba => by
    have hp : port a = port b := le_antisymm hab hba
    have hn : (⟨a.1, rootedTreeChildAdj a.2⟩ : {w // T.Adj v w}) =
        (⟨b.1, rootedTreeChildAdj b.2⟩ : {w // T.Adj v w}) := by
      apply boundedNeighborPort_injective T hΔ v
      exact hp
    have hval :
        (⟨a.1, rootedTreeChildAdj a.2⟩ : {w // T.Adj v w}).val =
          (⟨b.1, rootedTreeChildAdj b.2⟩ : {w // T.Adj v w}).val :=
      congrArg (fun z : {w // T.Adj v w} => z.val) hn
    exact Subtype.ext hval⟩
  letI : IsTotal α r := ⟨fun a b => le_total (port a) (port b)⟩
  exact (Finset.sort children.attach r).map (fun a => a.1)

theorem rootedTreeChildPortOrder {W : Type u} [Fintype W]
    (T : SimpleGraph W) {Δ : ℕ} (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) :
    ∃ l : List {w // w ∈ rootedTreeChildren T root v},
      l.Pairwise (fun a b =>
        boundedNeighborPort T hΔ v ⟨a.1, rootedTreeChildAdj a.2⟩ ≤
          boundedNeighborPort T hΔ v ⟨b.1, rootedTreeChildAdj b.2⟩) := by
  classical
  let children := rootedTreeChildren T root v
  let α := {w // w ∈ children}
  let port : α → Fin Δ := fun a =>
    boundedNeighborPort T hΔ v ⟨a.1, rootedTreeChildAdj a.2⟩
  let r : α → α → Prop := fun a b => port a ≤ port b
  letI : DecidableRel r := inferInstance
  letI : IsTrans α r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  letI : IsAntisymm α r := ⟨fun a b hab hba => by
    have hp : port a = port b := le_antisymm hab hba
    have hn : (⟨a.1, rootedTreeChildAdj a.2⟩ : {w // T.Adj v w}) =
        (⟨b.1, rootedTreeChildAdj b.2⟩ : {w // T.Adj v w}) := by
      apply boundedNeighborPort_injective T hΔ v
      exact hp
    have hval :
        (⟨a.1, rootedTreeChildAdj a.2⟩ : {w // T.Adj v w}).val =
          (⟨b.1, rootedTreeChildAdj b.2⟩ : {w // T.Adj v w}).val :=
      congrArg (fun z : {w // T.Adj v w} => z.val) hn
    exact Subtype.ext hval⟩
  letI : IsTotal α r := ⟨fun a b => le_total (port a) (port b)⟩
  refine ⟨Finset.sort children.attach r, ?_⟩
  simpa only [r, port, children] using (Finset.pairwise_sort children.attach r)

theorem rootedTreeChild_distance_succ {W : Type u} [Fintype W]
    {T : SimpleGraph W} (root v w : W)
    (hw : w ∈ rootedTreeChildren T root v) :
    T.dist root v + 1 = T.dist root w := by
  classical
  have hw' : w ∈ Finset.univ.filter
      (fun z => rootedTreeParentPredicate T root z v) := by
    simpa [rootedTreeChildren] using hw
  exact (Finset.mem_filter.mp hw').2.2

noncomputable def rootedTreeAncestor {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (root : W) : W → ℕ → W
  | v, 0 => v
  | v, k + 1 => if hv : v = root then root
      else rootedTreeAncestor hT root (rootedTreeParent hT root v hv) k

theorem rootedTreeAncestor_eq_root_of_dist_le {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (root v : W) (k : ℕ)
    (hkv : T.dist root v ≤ k) :
    rootedTreeAncestor hT root v k = root := by
  classical
  induction k generalizing v with
  | zero =>
      have hv : v = root := by
        have hzero : T.dist root v = 0 := by
          omega
        have heq := (hT.isConnected.dist_eq_zero_iff).mp hzero
        exact heq.symm
      simp [rootedTreeAncestor, hv]
  | succ k ih =>
      by_cases hv : v = root
      · simp [rootedTreeAncestor, hv]
      · have hp := rootedTreeParent_distance_lt hT root v hv
        have hpk : T.dist root (rootedTreeParent hT root v hv) ≤ k := by
          omega
        simp [rootedTreeAncestor, hv, ih _ hpk]

end Foundation
end RecognitionPhysics.Derivation
