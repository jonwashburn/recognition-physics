import RecognitionPhysics.Derivation.Foundation.WilsonRootedTreeSerialization

namespace RecognitionPhysics.Derivation
namespace Foundation

open Tree

universe u

def attachRight {α : Type u} : Tree α → Tree α → Tree α
  | .nil, s => s
  | .node a l r, s => .node a l (attachRight r s)

@[simp] theorem attachRight_nil {α : Type u} (s : Tree α) :
    attachRight (.nil : Tree α) s = s := rfl

theorem attachRight_numNodes {α : Type u} (t s : Tree α) :
    (attachRight t s).numNodes = t.numNodes + s.numNodes := by
  induction t with
  | nil => simp [attachRight]
  | node a l r ihl ihr =>
      simp only [attachRight, Tree.numNodes]
      rw [ihr]
      omega

theorem Tree.map_attachRight {α β : Type*} (f : α → β) (t s : Tree α) :
    (attachRight t s).map f = attachRight (t.map f) (s.map f) := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [attachRight, Tree.map]
      rw [ihr]

def treeLabelSet {α : Type u} [DecidableEq α] : Tree α → Finset α
  | .nil => ∅
  | .node a l r => insert a (treeLabelSet l ∪ treeLabelSet r)

@[simp] theorem treeLabelSet_nil {α : Type u} [DecidableEq α] :
    treeLabelSet (.nil : Tree α) = ∅ := rfl

@[simp] theorem treeLabelSet_node {α : Type u} [DecidableEq α]
    (a : α) (l r : Tree α) :
    treeLabelSet (.node a l r) = insert a (treeLabelSet l ∪ treeLabelSet r) := rfl

theorem treeLabelSet_attachRight {α : Type u} [DecidableEq α]
    (t s : Tree α) :
    treeLabelSet (attachRight t s) = treeLabelSet t ∪ treeLabelSet s := by
  induction t with
  | nil => simp [attachRight]
  | node a l r ihl ihr =>
      simp [attachRight, treeLabelSet_node, ihr,
        Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]

theorem treeLabelSet_attachRight_subset {α : Type u} [DecidableEq α]
    (t s : Tree α) :
    treeLabelSet (attachRight t s) ⊆ treeLabelSet t ∪ treeLabelSet s := by
  rw [treeLabelSet_attachRight]

theorem treeLabelSet_card_le_numNodes {α : Type u} [DecidableEq α]
    (t : Tree α) : (treeLabelSet t).card ≤ t.numNodes := by
  induction t with
  | nil => simp [treeLabelSet]
  | node a l r ihl ihr =>
      have hinsert := Finset.card_insert_le a (treeLabelSet l ∪ treeLabelSet r)
      have hunion := Finset.card_union_le (treeLabelSet l) (treeLabelSet r)
      simp only [treeLabelSet, Tree.numNodes]
      omega

def rootedPlaneForest {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (subtree : W → Tree W) : List W → Tree W
  | [] => .nil
  | v :: vs =>
      attachRight (subtree v) (rootedPlaneForest hΔ root subtree vs)

theorem rootedPlaneForest_label_mem_iff {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ) (root : W)
    (subtree : W → Tree W) (l : List W) (x : W) :
    x ∈ treeLabelSet (rootedPlaneForest hΔ root subtree l) ↔
      ∃ v ∈ l, x ∈ treeLabelSet (subtree v) := by
  induction l with
  | nil => simp [rootedPlaneForest]
  | cons v vs ih =>
      rw [rootedPlaneForest, treeLabelSet_attachRight]
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact ⟨v, List.mem_cons_self, hx⟩
        · obtain ⟨u, hu, hxu⟩ := ih.mp hx
          exact ⟨u, List.mem_cons_of_mem v hu, hxu⟩
      · rintro ⟨u, hu, hxu⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Finset.mem_union.mpr (Or.inl hxu)
        · exact Finset.mem_union.mpr (Or.inr (ih.mpr ⟨u, hu, hxu⟩))

noncomputable def rootedPlaneTree {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) : W → ℕ → Tree W := fun v k =>
  Nat.rec (motive := fun _ => W → Tree W)
    (fun v => .node v .nil .nil)
    (fun k prev v =>
      .node v
        (rootedPlaneForest hΔ root prev
          (rootedTreeChildList T hΔ root v))
        .nil)
    k v

theorem rootedPlaneTree_labels_subset_univ {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ) (root v : W) (k : ℕ) :
    treeLabelSet (rootedPlaneTree hT hΔ root v k) ⊆ Finset.univ := by
  intro x hx
  exact Finset.mem_univ x

theorem rootedPlaneTree_root_mem {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ) (root v : W) (k : ℕ) :
    v ∈ treeLabelSet (rootedPlaneTree hT hΔ root v k) := by
  cases k <;> simp [rootedPlaneTree, treeLabelSet]

theorem rootedTreeChildList_mem_iff {W : Type u} [Fintype W]
    (T : SimpleGraph W) {Δ : ℕ} (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v w : W) :
    w ∈ rootedTreeChildList T hΔ root v ↔
      w ∈ rootedTreeChildren T root v := by
  classical
  simp [rootedTreeChildList, Finset.mem_sort]

theorem rootedTreeChildList_nodup {W : Type u} [Fintype W]
    (T : SimpleGraph W) {Δ : ℕ} (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) :
    (rootedTreeChildList T hΔ root v).Nodup := by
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
    have hn : (⟨a.1, rootedTreeChildAdj a.2⟩ : {w : W // T.Adj v w}) =
        (⟨b.1, rootedTreeChildAdj b.2⟩ : {w : W // T.Adj v w}) := by
      apply boundedNeighborPort_injective T hΔ v
      exact hp
    exact Subtype.ext
      (show a.val = b.val from
        congrArg (fun z : {w : W // T.Adj v w} => z.val) hn)⟩
  letI : IsTotal α r := ⟨fun a b => le_total (port a) (port b)⟩
  have hs := (Finset.sort_nodup children.attach r).map
    (fun a b hab => Subtype.ext hab)
  simpa [rootedTreeChildList, children, α, port, r] using hs

theorem rootedTreeChildList_length {W : Type u} [Fintype W]
    (T : SimpleGraph W) {Δ : ℕ} (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) :
    (rootedTreeChildList T hΔ root v).length =
      (rootedTreeChildren T root v).card := by
  classical
  simp [rootedTreeChildList]

noncomputable def rootedTreeAmbientChildList
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι)
    {T : SimpleGraph W} (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v : W) : List W := by
  classical
  let children := rootedTreeChildren T root v
  let α := {w // w ∈ children}
  let port : α → Fin Δ := fun a =>
    boundedNeighborPort G hΔ (ι v)
      ⟨ι a.1, hEdge (rootedTreeChildAdj a.2)⟩
  let r : α → α → Prop := fun a b => port a ≤ port b
  letI : DecidableRel r := inferInstance
  letI : IsTrans α r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  letI : IsAntisymm α r := ⟨fun a b hab hba => by
    have hp : port a = port b := le_antisymm hab hba
    have hn : (⟨ι a.1, hEdge (rootedTreeChildAdj a.2)⟩ :
        {w : V // G.Adj (ι v) w}) =
        (⟨ι b.1, hEdge (rootedTreeChildAdj b.2)⟩ :
        {w : V // G.Adj (ι v) w}) := by
      apply boundedNeighborPort_injective G hΔ (ι v)
      exact hp
    exact Subtype.ext (hι (congrArg Subtype.val hn))⟩
  letI : IsTotal α r := ⟨fun a b => le_total (port a) (port b)⟩
  exact (Finset.sort children.attach r).map (fun a => a.1)

theorem rootedTreeAmbientChildList_mem_iff
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) {T : SimpleGraph W}
    (hι : Function.Injective ι)
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v w : W) :
    w ∈ rootedTreeAmbientChildList G hΔ ι hι hEdge root v ↔
      w ∈ rootedTreeChildren T root v := by
  classical
  simp [rootedTreeAmbientChildList, Finset.mem_sort]

theorem rootedTreeAmbientChildList_nodup
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) {T : SimpleGraph W}
    (hι : Function.Injective ι)
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v : W) :
    (rootedTreeAmbientChildList G hΔ ι hι hEdge root v).Nodup := by
  classical
  let children := rootedTreeChildren T root v
  let α := {w // w ∈ children}
  let port : α → Fin Δ := fun a =>
    boundedNeighborPort G hΔ (ι v)
      ⟨ι a.1, hEdge (rootedTreeChildAdj a.2)⟩
  let r : α → α → Prop := fun a b => port a ≤ port b
  letI : DecidableRel r := inferInstance
  letI : IsTrans α r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  letI : IsAntisymm α r := ⟨fun a b hab hba => by
    have hp : port a = port b := le_antisymm hab hba
    have hn : (⟨ι a.1, hEdge (rootedTreeChildAdj a.2)⟩ :
        {w : V // G.Adj (ι v) w}) =
        (⟨ι b.1, hEdge (rootedTreeChildAdj b.2)⟩ :
        {w : V // G.Adj (ι v) w}) := by
      apply boundedNeighborPort_injective G hΔ (ι v)
      exact hp
    exact Subtype.ext (hι (congrArg Subtype.val hn))⟩
  letI : IsTotal α r := ⟨fun a b => le_total (port a) (port b)⟩
  have hs := (Finset.sort_nodup children.attach r).map
    (fun a b hab => Subtype.ext hab)
  simpa [rootedTreeAmbientChildList, children, α, port, r] using hs

def treePreorder {α : Type u} : Tree α → List α
  | .nil => []
  | .node a l r => a :: (treePreorder l ++ treePreorder r)

@[simp] theorem treePreorder_nil {α : Type u} :
    treePreorder (.nil : Tree α) = [] := rfl

@[simp] theorem treePreorder_node {α : Type u} (a : α) (l r : Tree α) :
    treePreorder (.node a l r) = a :: (treePreorder l ++ treePreorder r) := rfl

theorem treePreorder_mem_iff {α : Type u} [DecidableEq α]
    (t : Tree α) (a : α) :
    a ∈ treePreorder t ↔ a ∈ treeLabelSet t := by
  induction t with
  | nil => simp [treePreorder, treeLabelSet]
  | node b l r ihl ihr =>
      simp only [treePreorder, treeLabelSet, List.mem_cons, List.mem_append,
        Finset.mem_insert, Finset.mem_union, ihl, ihr]

theorem treePreorder_attachRight {α : Type u}
    (t s : Tree α) :
    treePreorder (attachRight t s) = treePreorder t ++ treePreorder s := by
  induction t with
  | nil => simp [attachRight, treePreorder]
  | node a l r ihl ihr =>
      simp only [attachRight, treePreorder, List.append_assoc]
      rw [ihr]
      simp [List.append_assoc]

theorem treePreorder_toFinset_eq_treeLabelSet {α : Type u} [DecidableEq α]
    (t : Tree α) : (treePreorder t).toFinset = treeLabelSet t := by
  ext a
  simpa only [List.mem_toFinset] using treePreorder_mem_iff t a

theorem rootedPlaneForest_preorder_nodup
    {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ) (root : W)
    (subtree : W → Tree W) (l : List W)
    (hl : l.Nodup)
    (hsub : ∀ v, v ∈ l → (treePreorder (subtree v)).Nodup)
    (hdisj : ∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b →
      Disjoint (treeLabelSet (subtree a)) (treeLabelSet (subtree b))) :
    (treePreorder (rootedPlaneForest hΔ root subtree l)).Nodup := by
  induction l with
  | nil => simp [rootedPlaneForest, treePreorder]
  | cons a as ih =>
      have hanot : a ∉ as := by
        intro ha
        exact (List.pairwise_cons.mp hl).1 a ha rfl
      rw [rootedPlaneForest, treePreorder_attachRight]
      apply List.Nodup.append
      · exact hsub a (List.mem_cons_self)
      · apply ih
        · exact (List.pairwise_cons.mp hl).2
        · intro v hv
          exact hsub v (List.mem_cons_of_mem a hv)
        · intro x hx y hy hxy
          exact hdisj x (List.mem_cons_of_mem a hx) y
            (List.mem_cons_of_mem a hy) hxy
      · apply List.disjoint_left.mpr
        intro x hx₁ hx₂
        have hxa : x ∈ treeLabelSet (subtree a) :=
          (treePreorder_mem_iff (subtree a) x).mp hx₁
        obtain ⟨b, hb, hxb⟩ :=
          (rootedPlaneForest_label_mem_iff hΔ root subtree as x).mp
            ((treePreorder_mem_iff
              (rootedPlaneForest hΔ root subtree as) x).mp hx₂)
        have hab : a ≠ b := by
          intro heq
          subst b
          exact hanot hb
        exact Finset.disjoint_left.mp (hdisj a List.mem_cons_self b
          (List.mem_cons_of_mem a hb) hab) hxa hxb

theorem treePreorder_length {α : Type u} (t : Tree α) :
    (treePreorder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [treePreorder, List.length_cons, List.length_append, Tree.numNodes]
      omega

theorem treePreorder_map {α β : Type u} (f : α → β) (t : Tree α) :
    treePreorder (t.map f) = (treePreorder t).map f := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [Tree.map, treePreorder, List.map_cons, List.map_append, ihl, ihr]

theorem treeShape_numNodes {α : Type u} (t : Tree α) :
    (t.map (fun _ => ())).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [Tree.map, Tree.numNodes]
      rw [ihl, ihr]

theorem treePreorder_tail_length {α : Type u} (t : Tree α) :
    (treePreorder t).tail.length = t.numNodes - 1 := by
  cases t with
  | nil => rfl
  | node a l r =>
      simp only [treePreorder, List.tail_cons, List.length_append, Tree.numNodes]
      rw [treePreorder_length, treePreorder_length]
      omega

def treePorts {W : Type u} {Δ : ℕ} : Tree (W × Fin Δ) → List (Fin Δ) :=
  fun t => (treePreorder t).map Prod.snd

theorem treePorts_length {W : Type u} {Δ : ℕ}
    (t : Tree (W × Fin Δ)) :
    (treePorts t).length = t.numNodes := by
  simp [treePorts, treePreorder_length]

noncomputable def treePortCode {W : Type u} {Δ : ℕ}
    (t : Tree (W × Fin Δ)) (n : ℕ) (hn : t.numNodes = n) :
    TraversalCode Δ (n + 1) := by
  let shape : TraversalShape n :=
    ⟨t.map (fun _ => ()), by
      rw [Tree.mem_treesOfNumNodesEq]
      simpa [treeShape_numNodes] using hn⟩
  let ports : Fin n → Fin Δ := fun i =>
    (treePorts t).get ⟨i, by rw [treePorts_length, hn]; exact i.isLt⟩
  exact ⟨ULift.up shape, ports⟩

theorem treePortCode_shape {W : Type u} {Δ : ℕ}
    (t : Tree (W × Fin Δ)) (n : ℕ) (hn : t.numNodes = n) :
    (treePortCode t n hn).1.down.1 = t.map (fun _ => ()) := by
  rfl

noncomputable def rootedPortForest {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ)) :
    (l : List W) →
    (∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent) →
    Tree (W × Fin Δ)
  | [], _ => .nil
  | c :: cs, hmem =>
      attachRight
        (subtree c (boundedNeighborPort T hΔ parent
          ⟨c, rootedTreeChildAdj (hmem c List.mem_cons_self)⟩))
        (rootedPortForest hT hΔ root parent subtree cs
          (fun z hz => hmem z (List.mem_cons_of_mem c hz)))
termination_by l _ => l.length
decreasing_by simp_wf

noncomputable def rootedPortTree {W : Type u} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) : W → Fin Δ → ℕ → Tree (W × Fin Δ) := fun v incoming k =>
  Nat.rec (motive := fun _ => W → Fin Δ → Tree (W × Fin Δ))
    (fun v incoming => .node (v, incoming) .nil .nil)
    (fun k prev v incoming =>
      .node (v, incoming)
        (rootedPortForest hT hΔ root v
          (fun c port => prev c port)
          (rootedTreeChildList T hΔ root v)
          (fun c hc => (rootedTreeChildList_mem_iff T hΔ root v c).mp hc))
        .nil)
    k v incoming

noncomputable def rootedAmbientPortForest
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι)
    {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root : W) (parent : W)
    (subtree : W → Fin Δ → Tree (W × Fin Δ)) :
    (l : List W) →
    (∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent) →
    Tree (W × Fin Δ)
  | [], _ => .nil
  | c :: cs, hmem =>
      attachRight
        (subtree c (boundedNeighborPort G hΔ (ι parent)
          ⟨ι c, hEdge (rootedTreeChildAdj (hmem c List.mem_cons_self))⟩))
        (rootedAmbientPortForest G hΔ ι hι hEdge root parent subtree cs
          (fun z hz => hmem z (List.mem_cons_of_mem c hz)))
termination_by l _ => l.length
decreasing_by simp_wf

noncomputable def rootedAmbientPortTree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι)
    {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root : W) : W → Fin Δ → ℕ → Tree (W × Fin Δ) := fun v incoming k =>
  Nat.rec (motive := fun _ => W → Fin Δ → Tree (W × Fin Δ))
    (fun v incoming => .node (v, incoming) .nil .nil)
    (fun k prev v incoming =>
      .node (v, incoming)
        (rootedAmbientPortForest G hΔ ι hι hEdge root v
          (fun c port => prev c port)
          (rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
          (fun c hc =>
            (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge root v c).mp hc))
        .nil)
    k v incoming

theorem rootedAmbientPortForest_nil
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ))
    (hmem : ∀ c, c ∈ ([] : List W) → c ∈ rootedTreeChildren T root parent) :
    rootedAmbientPortForest G hΔ ι hι hEdge root parent subtree [] hmem = .nil := by
  simp [rootedAmbientPortForest]

theorem rootedAmbientPortTree_zero
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v : W) (incoming : Fin Δ) :
    rootedAmbientPortTree G hΔ ι hι hEdge root v incoming 0 =
      .node (v, incoming) .nil .nil := rfl

theorem rootedAmbientPortForest_label_mem_iff
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ))
    (l : List W)
    (hmem : ∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent)
    (z : W × Fin Δ) :
    z ∈ treeLabelSet (rootedAmbientPortForest G hΔ ι hι hEdge root parent
      subtree l hmem) ↔
      ∃ c, ∃ hc : c ∈ l, z ∈ treeLabelSet (subtree c
        (boundedNeighborPort G hΔ (ι parent)
          ⟨ι c, hEdge (rootedTreeChildAdj (hmem c hc))⟩)) := by
  induction l with
  | nil => simp [rootedAmbientPortForest]
  | cons c cs ih =>
      rw [rootedAmbientPortForest, treeLabelSet_attachRight]
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact ⟨c, List.mem_cons_self, hz⟩
        · obtain ⟨u, hu, hzu⟩ :=
            (ih (fun z hz => hmem z (List.mem_cons_of_mem c hz))).mp hz
          exact ⟨u, List.mem_cons_of_mem c hu, hzu⟩
      · rintro ⟨u, hu, hzu⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Finset.mem_union.mpr (Or.inl hzu)
        · exact Finset.mem_union.mpr
            (Or.inr ((ih (fun z hz => hmem z (List.mem_cons_of_mem c hz))).mpr
              ⟨u, hu, hzu⟩))

noncomputable def ambientPortNeighbor
    {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ) (v : V) (p : Fin Δ) : V :=
  by
    classical
    exact if hp : ∃ w : {w : V // G.Adj v w}, boundedNeighborPort G hΔ v w = p then
      (Classical.choose hp).1
    else v

theorem ambientPortNeighbor_spec
    {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ) (v : V)
    {w : V} (hw : G.Adj v w) :
    ambientPortNeighbor G hΔ v
      (boundedNeighborPort G hΔ v ⟨w, hw⟩) = w := by
  classical
  let p := boundedNeighborPort G hΔ v ⟨w, hw⟩
  rw [ambientPortNeighbor]
  split
  case isTrue hp =>
    have heq : Classical.choose hp = (⟨w, hw⟩ : {z : V // G.Adj v z}) := by
      apply boundedNeighborPort_injective G hΔ v
      simpa [p] using Classical.choose_spec hp
    exact congrArg (fun z : {z : V // G.Adj v z} => z.1) heq
  case isFalse hp =>
    exfalso
    apply hp
    exact ⟨⟨w, hw⟩, rfl⟩

theorem rootedTreeAmbientChildList_port_injective
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) {T : SimpleGraph W} (hι : Function.Injective ι)
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v : W) :
    Function.Injective (fun c : {c // c ∈ rootedTreeChildren T root v} =>
      boundedNeighborPort G hΔ (ι v)
        ⟨ι c.1, hEdge (rootedTreeChildAdj c.2)⟩) := by
  intro a b hab
  have hn : (⟨ι a.1, hEdge (rootedTreeChildAdj a.2)⟩ :
      {w : V // G.Adj (ι v) w}) =
      (⟨ι b.1, hEdge (rootedTreeChildAdj b.2)⟩ :
      {w : V // G.Adj (ι v) w}) := by
    apply boundedNeighborPort_injective G hΔ (ι v)
    exact hab
  apply Subtype.ext
  exact hι (congrArg Subtype.val hn)

theorem ambientPortNeighbor_child_spec
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) {T : SimpleGraph W} (hι : Function.Injective ι)
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root v c : W) (hc : c ∈ rootedTreeChildren T root v) :
    ambientPortNeighbor G hΔ (ι v)
      (boundedNeighborPort G hΔ (ι v)
        ⟨ι c, hEdge (rootedTreeChildAdj hc)⟩) = ι c := by
  exact ambientPortNeighbor_spec G hΔ (ι v) (hEdge (rootedTreeChildAdj hc))

theorem rootedTreeAncestor_adj
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (root x : W) {k : ℕ}
    (hk : 0 < k) (hkd : k ≤ T.dist root x) :
    T.Adj (rootedTreeAncestor hT root x k)
      (rootedTreeAncestor hT root x (k - 1)) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
        have hx : x ≠ root := by
          intro hxr
          subst x
          simp at hkd
        simp only [rootedTreeAncestor, Nat.succ_eq_add_one, Nat.zero_add,
          dif_neg hx, Nat.add_sub_cancel]
        exact (rootedTreeParent_spec hT root x hx).1
      | succ k =>
        have hx : x ≠ root := by
          intro hxr
          subst x
          simp at hkd
        have hspec := rootedTreeParent_spec hT root x hx
        have hdist := hspec.2
        have hpk : k + 1 ≤ T.dist root (rootedTreeParent hT root x hx) := by
          omega
        have hi := ih (x := rootedTreeParent hT root x hx)
          (by omega) hpk
        simp only [rootedTreeAncestor, Nat.succ_eq_add_one, dif_neg hx,
          Nat.add_sub_cancel]
        exact hi

theorem rootedTreeAncestor_dist_sub
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (root x : W) (k : ℕ)
    (hkd : k ≤ T.dist root x) :
    T.dist root (rootedTreeAncestor hT root x k) = T.dist root x - k := by
  induction k generalizing x with
  | zero => simp [rootedTreeAncestor]
  | succ k ih =>
      have hx : x ≠ root := by
        intro hxr
        subst x
        simp at hkd
      have hspec := rootedTreeParent_spec hT root x hx
      have hdist := hspec.2
      have hpk : k ≤ T.dist root (rootedTreeParent hT root x hx) := by
        omega
      rw [rootedTreeAncestor]
      simp only [dif_neg hx]
      rw [ih (x := rootedTreeParent hT root x hx) hpk]
      omega

theorem rootedTreeAncestor_succ_is_parent
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) (root x : W) (k : ℕ)
    (hkm : k < T.dist root x) :
    rootedTreeAncestor hT root x (k + 1) =
      rootedTreeParent hT root (rootedTreeAncestor hT root x k) (by
        have hd := rootedTreeAncestor_dist_sub hT root x k (Nat.le_of_lt hkm)
        change T.dist root (rootedTreeAncestor hT root x k) = T.dist root x - k at hd
        intro heq
        rw [heq] at hd
        simp at hd
        omega) := by
  let v := rootedTreeAncestor hT root x k
  have hv : v ≠ root := by
    intro heq
    have hd := rootedTreeAncestor_dist_sub hT root x k (Nat.le_of_lt hkm)
    change T.dist root v = T.dist root x - k at hd
    rw [heq] at hd
    simp at hd
    omega
  have ha := rootedTreeAncestor_adj hT root x (k := k + 1)
    (by omega) (Nat.succ_le_of_lt hkm)
  have hpred : rootedTreeParentPredicate T root v
      (rootedTreeAncestor hT root x (k + 1)) := by
    constructor
    · simpa [v] using ha
    · have hd₁ := rootedTreeAncestor_dist_sub hT root x k
        (Nat.le_of_lt hkm)
      have hd₂ := rootedTreeAncestor_dist_sub hT root x (k + 1)
        (Nat.succ_le_of_lt hkm)
      change T.dist root v = T.dist root x - k at hd₁
      change T.dist root (rootedTreeAncestor hT root x (k + 1)) =
        T.dist root x - (k + 1) at hd₂
      omega
  exact (rootedTreeParent_eq_of_predicate hT root v _ hv hpred).symm

theorem rootedPlaneTree_mem_of_ancestor
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v x : W) (m k : ℕ)
    (hmd : m ≤ T.dist root x)
    (hanc : rootedTreeAncestor hT root x m = v)
    (hmk : m ≤ k) :
    x ∈ treeLabelSet (rootedPlaneTree hT hΔ root v k) := by
  induction m generalizing v x k with
  | zero =>
      have hvx : x = v := by simpa [rootedTreeAncestor] using hanc
      subst v
      exact rootedPlaneTree_root_mem hT hΔ root x k
  | succ m ih =>
      cases k with
      | zero => omega
      | succ k =>
        have hmk' : m ≤ k := by omega
        let c := rootedTreeAncestor hT root x m
        have hcanc : rootedTreeAncestor hT root x m = c := rfl
        have hadj : T.Adj c v := by
          have ha := rootedTreeAncestor_adj hT root x (k := m + 1)
            (by omega) hmd
          simpa [c, hanc] using ha.symm
        have hdistc : T.dist root c = T.dist root x - m := by
          exact rootedTreeAncestor_dist_sub hT root x m (by omega)
        have hdistv : T.dist root v = T.dist root x - (m + 1) := by
          rw [← hanc]
          exact rootedTreeAncestor_dist_sub hT root x (m + 1) hmd
        have hcchild : c ∈ rootedTreeChildren T root v := by
          simp only [rootedTreeChildren, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨hadj.symm, by omega⟩
        have hsub := ih (v := c) (x := x) (k := k)
          (by omega) hcanc hmk'
        have hlist : c ∈ rootedTreeChildList T hΔ root v :=
          (rootedTreeChildList_mem_iff T hΔ root v c).mpr hcchild
        have hforest := (rootedPlaneForest_label_mem_iff hΔ root
          (fun u => rootedPlaneTree hT hΔ root u k)
          (rootedTreeChildList T hΔ root v) x).mpr
          ⟨c, hlist, hsub⟩
        simpa [rootedPlaneTree, treeLabelSet] using (Or.inr hforest)

theorem rootedPlaneTree_mem_implies_ancestor
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v x : W) (k : ℕ)
    (hmem : x ∈ treeLabelSet (rootedPlaneTree hT hΔ root v k)) :
    ∃ m ≤ k, rootedTreeAncestor hT root x m = v := by
  classical
  induction k generalizing v x with
  | zero =>
      have hxv : x = v := by
        simpa [rootedPlaneTree, treeLabelSet] using hmem
      refine ⟨0, le_rfl, ?_⟩
      simpa [rootedTreeAncestor, hxv]
  | succ k ih =>
      have hmem' : x = v ∨
          x ∈ treeLabelSet (rootedPlaneForest hΔ root
            (fun u => rootedPlaneTree hT hΔ root u k)
            (rootedTreeChildList T hΔ root v)) := by
        simpa [rootedPlaneTree, treeLabelSet] using hmem
      rcases hmem' with rfl | hforest
      · refine ⟨0, by omega, ?_⟩
        simp [rootedTreeAncestor]
      · obtain ⟨c, hc, hsub⟩ :=
          (rootedPlaneForest_label_mem_iff hΔ root
            (fun u => rootedPlaneTree hT hΔ root u k)
            (rootedTreeChildList T hΔ root v) x).mp hforest
        obtain ⟨m, hmk, hanc⟩ := ih (v := c) (x := x) hsub
        have hcchild : c ∈ rootedTreeChildren T root v :=
          (rootedTreeChildList_mem_iff T hΔ root v c).mp hc
        have hcpred : rootedTreeParentPredicate T root c v := by
          have hc' : c ∈ Finset.univ.filter
              (fun z => rootedTreeParentPredicate T root z v) := by
            simpa [rootedTreeChildren] using hcchild
          exact (Finset.mem_filter.mp hc').2
        have hcne : c ≠ root := by
          intro hcr
          have hdist := rootedTreeChild_distance_succ (T := T) root v root
            (by simpa [hcr] using hcchild)
          have hzero : T.dist root root = 0 := by simp
          omega
        have hmd : m ≤ T.dist root x := by
          by_contra hnot
          have hle : T.dist root x ≤ m := Nat.le_of_not_ge hnot
          have hroot := rootedTreeAncestor_eq_root_of_dist_le hT root x m hle
          exact hcne (by rw [← hanc, hroot])
        have hchilddist := rootedTreeChild_distance_succ (T := T) root v c hcchild
        have hdist : T.dist root c = T.dist root x - m := by
          calc
            T.dist root c = T.dist root (rootedTreeAncestor hT root x m) := by
              rw [hanc]
            _ = T.dist root x - m :=
              rootedTreeAncestor_dist_sub hT root x m hmd
        have hlt : m < T.dist root x := by omega
        have hstep := rootedTreeAncestor_succ_is_parent hT root x m hlt
        have hparent := rootedTreeParent_eq_of_predicate hT root c v hcne hcpred
        refine ⟨m + 1, by omega, ?_⟩
        simpa [hanc, hparent] using hstep

theorem rootedPlaneTree_child_labels_disjoint
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v c₁ c₂ x : W) (k : ℕ)
    (hc₁ : c₁ ∈ rootedTreeChildren T root v)
    (hc₂ : c₂ ∈ rootedTreeChildren T root v)
    (hne : c₁ ≠ c₂)
    (h₁ : x ∈ treeLabelSet (rootedPlaneTree hT hΔ root c₁ k))
    (h₂ : x ∈ treeLabelSet (rootedPlaneTree hT hΔ root c₂ k)) : False := by
  obtain ⟨m₁, hm₁, ha₁⟩ := rootedPlaneTree_mem_implies_ancestor
    hT hΔ root c₁ x k h₁
  obtain ⟨m₂, hm₂, ha₂⟩ := rootedPlaneTree_mem_implies_ancestor
    hT hΔ root c₂ x k h₂
  have hc₁ne : c₁ ≠ root := by
    intro hcr
    have hd := rootedTreeChild_distance_succ (T := T) root v root
      (by simpa [hcr] using hc₁)
    have hzero : T.dist root root = 0 := by simp
    omega
  have hc₂ne : c₂ ≠ root := by
    intro hcr
    have hd := rootedTreeChild_distance_succ (T := T) root v root
      (by simpa [hcr] using hc₂)
    have hzero : T.dist root root = 0 := by simp
    omega
  have hm₁d : m₁ ≤ T.dist root x := by
    by_contra hnot
    have hle : T.dist root x ≤ m₁ := Nat.le_of_not_ge hnot
    have hroot := rootedTreeAncestor_eq_root_of_dist_le hT root x m₁ hle
    exact hc₁ne (by rw [← ha₁, hroot])
  have hm₂d : m₂ ≤ T.dist root x := by
    by_contra hnot
    have hle : T.dist root x ≤ m₂ := Nat.le_of_not_ge hnot
    have hroot := rootedTreeAncestor_eq_root_of_dist_le hT root x m₂ hle
    exact hc₂ne (by rw [← ha₂, hroot])
  have hd₁ := rootedTreeAncestor_dist_sub hT root x m₁ hm₁d
  have hd₂ := rootedTreeAncestor_dist_sub hT root x m₂ hm₂d
  rw [ha₁] at hd₁
  rw [ha₂] at hd₂
  have hm_eq : m₁ = m₂ := by
    have hcv : T.dist root c₁ = T.dist root c₂ := by
      have hdist₁ := rootedTreeChild_distance_succ (T := T) root v c₁ hc₁
      have hdist₂ := rootedTreeChild_distance_succ (T := T) root v c₂ hc₂
      omega
    apply (tsub_right_inj hm₁d hm₂d).mp
    exact hd₁.symm.trans (hcv.trans hd₂)
  apply hne
  rw [← ha₁, ← ha₂, hm_eq]

theorem rootedPlaneTree_child_labels_not_parent
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v c : W) (k : ℕ)
    (hc : c ∈ rootedTreeChildren T root v)
    (hmem : v ∈ treeLabelSet (rootedPlaneTree hT hΔ root c k)) : False := by
  obtain ⟨m, hmk, hanc⟩ := rootedPlaneTree_mem_implies_ancestor
    hT hΔ root c v k hmem
  have hcne : c ≠ root := by
    intro hcr
    have hd := rootedTreeChild_distance_succ (T := T) root v root
      (by simpa [hcr] using hc)
    have hzero : T.dist root root = 0 := by simp
    omega
  have hmd : m ≤ T.dist root v := by
    by_contra hnot
    have hle : T.dist root v ≤ m := Nat.le_of_not_ge hnot
    have hroot := rootedTreeAncestor_eq_root_of_dist_le hT root v m hle
    exact hcne (by rw [← hanc, hroot])
  have hd := rootedTreeAncestor_dist_sub hT root v m hmd
  rw [hanc] at hd
  have hchilddist := rootedTreeChild_distance_succ (T := T) root v c hc
  omega

theorem rootedPlaneTree_preorder_nodup
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (k : ℕ) :
    (treePreorder (rootedPlaneTree hT hΔ root v k)).Nodup := by
  induction k generalizing v with
  | zero => simp [rootedPlaneTree, treePreorder]
  | succ k ih =>
      let l := rootedTreeChildList T hΔ root v
      let subtree : W → Tree W := fun u => rootedPlaneTree hT hΔ root u k
      have hl : l.Nodup := by
        exact rootedTreeChildList_nodup T hΔ root v
      have hsub : ∀ u, u ∈ l → (treePreorder (subtree u)).Nodup := by
        intro u hu
        exact ih u
      have hdisj : ∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b →
          Disjoint (treeLabelSet (subtree a)) (treeLabelSet (subtree b)) := by
        intro a ha b hb hab
        exact Finset.disjoint_left.mpr (fun x hxa hxb =>
          rootedPlaneTree_child_labels_disjoint hT hΔ root v a b x k
            ((rootedTreeChildList_mem_iff T hΔ root v a).mp ha)
            ((rootedTreeChildList_mem_iff T hΔ root v b).mp hb) hab hxa hxb)
      have hforest := rootedPlaneForest_preorder_nodup hΔ root subtree l hl hsub hdisj
      have hroot : v ∉ treePreorder (rootedPlaneForest hΔ root subtree l) := by
        intro hv
        have hlabel := (treePreorder_mem_iff
          (rootedPlaneForest hΔ root subtree l) v).mp hv
        obtain ⟨c, hc, hvc⟩ :=
          (rootedPlaneForest_label_mem_iff hΔ root subtree l v).mp hlabel
        exact rootedPlaneTree_child_labels_not_parent hT hΔ root v c k
          ((rootedTreeChildList_mem_iff T hΔ root v c).mp hc) hvc
      change (treePreorder (rootedPlaneTree hT hΔ root v (k + 1))).Nodup
      simp only [rootedPlaneTree, treePreorder]
      apply List.Nodup.cons
      · simpa [subtree, l] using hroot
      · simpa [subtree, l] using hforest

theorem rootedPlaneTree_labels_card_eq_numNodes
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (k : ℕ) :
    (treeLabelSet (rootedPlaneTree hT hΔ root v k)).card =
      (rootedPlaneTree hT hΔ root v k).numNodes := by
  rw [← treePreorder_toFinset_eq_treeLabelSet]
  rw [List.toFinset_card_of_nodup
    (rootedPlaneTree_preorder_nodup hT hΔ root v k)]
  exact treePreorder_length _

theorem rootedPlaneTree_labels_eq_univ_of_dist_le
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (k : ℕ)
    (hk : ∀ x : W, T.dist root x ≤ k) :
    treeLabelSet (rootedPlaneTree hT hΔ root root k) = Finset.univ := by
  ext x
  constructor
  · intro _
    exact Finset.mem_univ x
  · intro _
    apply rootedPlaneTree_mem_of_ancestor hT hΔ root root x
      (T.dist root x) k (le_rfl)
    · exact rootedTreeAncestor_eq_root_of_dist_le hT root x
        (T.dist root x) le_rfl
    · exact hk x

theorem rootedTree_dist_le_card_sub_one
    {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (u v : W) :
    T.dist u v ≤ Fintype.card W - 1 := by
  obtain ⟨p, hp, hlen⟩ := hT.isConnected.exists_path_of_dist u v
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hlen
  have hlt : p.length < Fintype.card W := hpath.length_lt
  omega

theorem rootedPlaneTree_labels_eq_univ
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) :
    treeLabelSet (rootedPlaneTree hT hΔ root root (Fintype.card W)) =
      Finset.univ := by
  apply rootedPlaneTree_labels_eq_univ_of_dist_le hT hΔ root
  intro x
  exact (rootedTree_dist_le_card_sub_one hT root x).trans
    (Nat.sub_le (Fintype.card W) 1)

theorem rootedPlaneTree_numNodes_ge_card
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) :
    Fintype.card W ≤
      (rootedPlaneTree hT hΔ root root (Fintype.card W)).numNodes := by
  have hcard := treeLabelSet_card_le_numNodes
    (rootedPlaneTree hT hΔ root root (Fintype.card W))
  rw [rootedPlaneTree_labels_eq_univ hT hΔ root] at hcard
  simpa using hcard

def ambientPortValid
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (parent : V) : Tree (W × Fin Δ) → Prop
  | .nil => True
  | .node z l r =>
      G.Adj parent (ι z.1) ∧
        ambientPortNeighbor G hΔ parent z.2 = ι z.1 ∧
        ambientPortValid G hΔ ι (ι z.1) l ∧
        ambientPortValid G hΔ ι parent r

def ambientLabels
    {V W : Type*} {Δ : ℕ} (ι : W → V) : Tree (W × Fin Δ) → Tree V :=
  Tree.map (fun z => ι z.1)

theorem treeLabelSet_ambientLabels_image
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {Δ : ℕ} (ι : W → V) (t : Tree (W × Fin Δ)) :
    treeLabelSet (ambientLabels ι t) =
      (treeLabelSet t).image (fun z => ι z.1) := by
  induction t with
  | nil => rfl
  | node z l r ihl ihr =>
      simp only [ambientLabels, Tree.map, treeLabelSet, Finset.image_insert,
        Finset.image_union]
      change insert (ι z.1)
        (treeLabelSet (ambientLabels ι l) ∪ treeLabelSet (ambientLabels ι r)) = _
      rw [ihl, ihr]

theorem treeLabelSet_map_image
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (t : Tree α) :
    treeLabelSet (t.map f) = (treeLabelSet t).image f := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [Tree.map, treeLabelSet, Finset.image_insert,
        Finset.image_union]
      rw [ihl, ihr]

theorem list_append_eq_append_of_length_eq {α : Type*}
    {a b c d : List α} (h : a ++ b = c ++ d)
    (hlen : a.length = c.length) : a = c ∧ b = d := by
  induction a generalizing c b d with
  | nil =>
      cases c with
      | nil => simpa using h
      | cons c cs => simp at hlen
  | cons a as ih =>
      cases c with
      | nil => simp at hlen
      | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨hac, htail⟩ := h
          have hlen' : as.length = cs.length := by simpa using hlen
          obtain ⟨has, hbd⟩ := ih htail hlen'
          exact ⟨by simp [hac, has], hbd⟩

theorem ambientLabels_eq_of_shape_ports
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι₁ : W₁ → V) (ι₂ : W₂ → V)
    (parent : V) (t₁ : Tree (W₁ × Fin Δ)) (t₂ : Tree (W₂ × Fin Δ))
    (hshape : t₁.map (fun _ => ()) = t₂.map (fun _ => ()))
    (hports : treePorts t₁ = treePorts t₂)
    (hvalid₁ : ambientPortValid G hΔ ι₁ parent t₁)
    (hvalid₂ : ambientPortValid G hΔ ι₂ parent t₂) :
    ambientLabels ι₁ t₁ = ambientLabels ι₂ t₂ := by
  induction t₁ generalizing t₂ parent with
  | nil =>
      cases t₂ with
      | nil => rfl
      | node z l r => cases hshape
  | node z₁ l₁ r₁ ihl₁ ihr₁ =>
      cases t₂ with
      | nil => cases hshape
      | node z₂ l₂ r₂ =>
          simp only [Tree.map] at hshape
          injection hshape with hzshape hls hrs
          have hports' :
              z₁.2 :: (treePorts l₁ ++ treePorts r₁) =
                z₂.2 :: (treePorts l₂ ++ treePorts r₂) := by
            simpa only [treePorts, treePreorder, List.map_cons,
              List.map_append] using hports
          have hzport : z₁.2 = z₂.2 := (List.cons.inj hports').1
          have htail : treePorts l₁ ++ treePorts r₁ =
              treePorts l₂ ++ treePorts r₂ := (List.cons.inj hports').2
          have hlenL : (treePorts l₁).length = (treePorts l₂).length := by
            rw [treePorts_length, treePorts_length]
            simpa only [treeShape_numNodes] using congrArg Tree.numNodes hls
          obtain ⟨hleft, hright⟩ :=
            list_append_eq_append_of_length_eq htail hlenL
          rcases hvalid₁ with ⟨hedge₁, hdec₁, hvl₁, hvr₁⟩
          rcases hvalid₂ with ⟨hedge₂, hdec₂, hvl₂, hvr₂⟩
          have hnode : ι₁ z₁.1 = ι₂ z₂.1 := by
            calc
              ι₁ z₁.1 = ambientPortNeighbor G hΔ parent z₁.2 := hdec₁.symm
              _ = ambientPortNeighbor G hΔ parent z₂.2 := by rw [hzport]
              _ = ι₂ z₂.1 := hdec₂
          have hvl₂' : ambientPortValid G hΔ ι₂ (ι₁ z₁.1) l₂ := by
            simpa [hnode] using hvl₂
          have hleft' := ihl₁ (t₂ := l₂) (parent := ι₁ z₁.1)
            hls hleft hvl₁ hvl₂'
          have hright' := ihr₁ (t₂ := r₂) (parent := parent)
            hrs hright hvr₁ hvr₂
          change Tree.node (ι₁ z₁.1) (ambientLabels ι₁ l₁)
            (ambientLabels ι₁ r₁) =
            Tree.node (ι₂ z₂.1) (ambientLabels ι₂ l₂)
              (ambientLabels ι₂ r₂)
          rw [hnode, hleft', hright']

theorem ambientPortValid_attachRight
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (parent : V) (t s : Tree (W × Fin Δ))
    (ht : ambientPortValid G hΔ ι parent t)
    (hs : ambientPortValid G hΔ ι parent s) :
    ambientPortValid G hΔ ι parent (attachRight t s) := by
  induction t with
  | nil => simpa [attachRight] using hs
  | node z l r ihl ihr =>
      rw [attachRight]
      rcases ht with ⟨hedge, hdec, hleft, hright⟩
      exact ⟨hedge, hdec, hleft, ihr hright⟩

theorem rootedAmbientPortForest_valid
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ))
    (l : List W)
    (hmem : ∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent)
    (hsub : ∀ c (hc : c ∈ l),
      ambientPortValid G hΔ ι (ι parent)
        (subtree c (boundedNeighborPort G hΔ (ι parent)
          ⟨ι c, hEdge (rootedTreeChildAdj
            ((rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
              root parent c).mp ((rootedTreeAmbientChildList_mem_iff
                G hΔ ι hι hEdge root parent c).mpr (hmem c hc))))⟩)))
    :
    ambientPortValid G hΔ ι (ι parent)
      (rootedAmbientPortForest G hΔ ι hι hEdge root parent subtree l hmem) := by
  induction l with
  | nil => simp [rootedAmbientPortForest, ambientPortValid]
  | cons c cs ih =>
      rw [rootedAmbientPortForest]
      have hc : c ∈ rootedTreeChildren T root parent := hmem c List.mem_cons_self
      have hport : ambientPortNeighbor G hΔ (ι parent)
          (boundedNeighborPort G hΔ (ι parent)
            ⟨ι c, hEdge (rootedTreeChildAdj hc)⟩) = ι c :=
        ambientPortNeighbor_spec G hΔ (ι parent)
          (hEdge (rootedTreeChildAdj hc))
      apply ambientPortValid_attachRight
      · exact hsub c List.mem_cons_self
      · apply ih
        · intro z hz
          exact hsub z (List.mem_cons_of_mem c hz)

theorem rootedAmbientPortForest_shape_eq
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ))
    (subtreeW : W → Tree W) (l : List W)
    (hmem : ∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent)
    (hshape : ∀ c p, (subtree c p).map (fun _ => ()) =
      (subtreeW c).map (fun _ => ())) :
      (rootedAmbientPortForest G hΔ ι hι hEdge root parent subtree l hmem).map
        (fun _ => ()) =
      (rootedPlaneForest (W := W) (T := T) (Δ := Δ)
        hTΔ root subtreeW l).map (fun _ => ()) := by
  induction l with
  | nil => simp only [rootedAmbientPortForest, rootedPlaneForest, Tree.map]
  | cons c cs ih =>
      have hc : c ∈ rootedTreeChildren T root parent := hmem c List.mem_cons_self
      have hcs : ∀ z, z ∈ cs → z ∈ rootedTreeChildren T root parent :=
        fun z hz => hmem z (List.mem_cons_of_mem c hz)
      simp only [rootedAmbientPortForest, rootedPlaneForest]
      rw [Tree.map_attachRight, Tree.map_attachRight]
      rw [hshape c (boundedNeighborPort G hΔ (ι parent)
        ⟨ι c, hEdge (rootedTreeChildAdj hc)⟩)]
      rw [ih hcs]

theorem rootedAmbientPortForest_proj_eq
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root parent : W) (subtree : W → Fin Δ → Tree (W × Fin Δ))
    (subtreeW : W → Tree W) (l : List W)
    (hmem : ∀ c, c ∈ l → c ∈ rootedTreeChildren T root parent)
    (hproj : ∀ c p, (subtree c p).map Prod.fst = subtreeW c) :
      (rootedAmbientPortForest G hΔ ι hι hEdge root parent subtree l hmem).map
        Prod.fst =
      rootedPlaneForest (W := W) (T := T) (Δ := Δ)
        hTΔ root subtreeW l := by
  induction l with
  | nil => simp only [rootedAmbientPortForest, rootedPlaneForest, Tree.map]
  | cons c cs ih =>
      have hc : c ∈ rootedTreeChildren T root parent := hmem c List.mem_cons_self
      have hcs : ∀ z, z ∈ cs → z ∈ rootedTreeChildren T root parent :=
        fun z hz => hmem z (List.mem_cons_of_mem c hz)
      simp only [rootedAmbientPortForest, rootedPlaneForest]
      rw [Tree.map_attachRight]
      rw [hproj c (boundedNeighborPort G hΔ (ι parent)
        ⟨ι c, hEdge (rootedTreeChildAdj hc)⟩)]
      rw [ih hcs]

noncomputable def rootedAmbientLocalPortTree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) : W → Fin Δ → ℕ → Tree (W × Fin Δ) := fun v incoming k =>
  Nat.rec (motive := fun _ => W → Fin Δ → Tree (W × Fin Δ))
    (fun v incoming => .node (v, incoming) .nil .nil)
    (fun k prev v incoming =>
      .node (v, incoming)
        (rootedAmbientPortForest G hΔ ι hι hEdge root v
          (fun c port => prev c port)
          (rootedTreeChildList T hTΔ root v)
          (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc))
        .nil)
    k v incoming

theorem rootedAmbientLocalPortTree_shape_eq
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hT : T.IsTree) (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (incoming : Fin Δ) (k : ℕ) :
    (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root v incoming k).map
        (fun _ => ()) =
      (rootedPlaneTree hT hTΔ root v k).map (fun _ => ()) := by
  induction k generalizing v incoming with
  | zero => rfl
  | succ k ih =>
      simp only [rootedAmbientLocalPortTree, rootedPlaneTree, Tree.map]
      apply congrArg (fun t : Tree Unit => Tree.node () t Tree.nil)
      exact rootedAmbientPortForest_shape_eq G hΔ ι hι hEdge hTΔ
        (root := root) (parent := v)
        (subtree := fun c p => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p k)
        (subtreeW := fun c => rootedPlaneTree hT hTΔ root c k)
        (l := rootedTreeChildList T hTΔ root v)
        (hmem := fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc)
        (hshape := fun c p => ih c p)

theorem rootedAmbientLocalPortTree_proj_eq
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hT : T.IsTree) (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (incoming : Fin Δ) (k : ℕ) :
    (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root v incoming k).map
        Prod.fst = rootedPlaneTree hT hTΔ root v k := by
  induction k generalizing v incoming with
  | zero => rfl
  | succ k ih =>
      simp only [rootedAmbientLocalPortTree, rootedPlaneTree, Tree.map]
      apply congrArg (fun t : Tree W => Tree.node v t Tree.nil)
      exact rootedAmbientPortForest_proj_eq G hΔ ι hι hEdge hTΔ
        (root := root) (parent := v)
        (subtree := fun c p =>
          rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p k)
        (subtreeW := fun c => rootedPlaneTree hT hTΔ root c k)
        (l := rootedTreeChildList T hTΔ root v)
        (hmem := fun c hc =>
          (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc)
        (hproj := fun c p => ih c p)

theorem rootedAmbientLocalPortTree_labels_eq_image
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hT : T.IsTree) (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (incoming : Fin Δ) (k : ℕ) :
    treeLabelSet (ambientLabels ι
      (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root v incoming k)) =
      (treeLabelSet (rootedPlaneTree hT hTΔ root v k)).image ι := by
  calc
    treeLabelSet (ambientLabels ι
        (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root v incoming k)) =
        (treeLabelSet (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ
          root v incoming k)).image (fun z => ι z.1) :=
      treeLabelSet_ambientLabels_image ι _
    _ = (treeLabelSet ((rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ
          root v incoming k).map Prod.fst)).image ι := by
      rw [treeLabelSet_map_image]
      rw [Finset.image_image]
      apply Finset.image_congr
      intro z hz
      rfl
    _ = (treeLabelSet (rootedPlaneTree hT hTΔ root v k)).image ι := by
      rw [rootedAmbientLocalPortTree_proj_eq G hΔ ι hι hT hEdge hTΔ]

theorem rootedAmbientLocalPortForest_labels_eq_image
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hT : T.IsTree) (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (k : ℕ) :
    treeLabelSet (ambientLabels ι
      (rootedAmbientPortForest G hΔ ι hι hEdge root v
        (fun c p => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p k)
        (rootedTreeChildList T hTΔ root v)
        (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc))) =
      (treeLabelSet (rootedPlaneForest hTΔ root
        (fun c => rootedPlaneTree hT hTΔ root c k)
        (rootedTreeChildList T hTΔ root v))).image ι := by
  let l := rootedTreeChildList T hTΔ root v
  let subtree := fun c p =>
    rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p k
  let subtreeW := fun c => rootedPlaneTree hT hTΔ root c k
  let hmem : ∀ c, c ∈ l → c ∈ rootedTreeChildren T root v :=
    fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc
  let hproj : ∀ c p, (subtree c p).map Prod.fst = subtreeW c :=
    fun c p => rootedAmbientLocalPortTree_proj_eq G hΔ ι hι hT hEdge hTΔ root c p k
  calc
    treeLabelSet (ambientLabels ι
        (rootedAmbientPortForest G hΔ ι hι hEdge root v subtree l hmem)) =
        (treeLabelSet (rootedAmbientPortForest G hΔ ι hι hEdge root v subtree
          l hmem)).image (fun z => ι z.1) :=
      treeLabelSet_ambientLabels_image ι _
    _ = (treeLabelSet ((rootedAmbientPortForest G hΔ ι hι hEdge root v
          subtree l hmem).map Prod.fst)).image ι := by
      rw [treeLabelSet_map_image, Finset.image_image]
      apply Finset.image_congr
      intro z hz
      rfl
    _ = (treeLabelSet (rootedPlaneForest hTΔ root subtreeW l)).image ι := by
      rw [rootedAmbientPortForest_proj_eq G hΔ ι hι hEdge hTΔ
        (root := root) (parent := v) (subtree := subtree)
        (subtreeW := subtreeW) (l := l) (hmem := hmem) (hproj := hproj)]

theorem rootedAmbientLocalPortForest_carrier_image
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hT : T.IsTree) (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (hn : 0 < Fintype.card W) :
    insert (ι root)
        (treeLabelSet (ambientLabels ι
          (rootedAmbientPortForest G hΔ ι hι hEdge root root
            (fun c p => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p
              (Fintype.card W - 1))
            (rootedTreeChildList T hTΔ root root)
            (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root root c).mp hc)))) =
      (Finset.univ : Finset W).image ι := by
  let forest := rootedAmbientPortForest G hΔ ι hι hEdge root root
    (fun c p => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p
      (Fintype.card W - 1))
    (rootedTreeChildList T hTΔ root root)
    (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root root c).mp hc)
  let forestW := rootedPlaneForest hTΔ root
    (fun c => rootedPlaneTree hT hTΔ root c (Fintype.card W - 1))
    (rootedTreeChildList T hTΔ root root)
  have hfull := rootedPlaneTree_labels_eq_univ hT hTΔ root
  have hsucc : Fintype.card W = (Fintype.card W - 1) + 1 := by omega
  have hdecomp :
      treeLabelSet (rootedPlaneTree hT hTΔ root root (Fintype.card W)) =
        insert root (treeLabelSet forestW) := by
    rw [hsucc]
    simp [rootedPlaneTree, forestW, treeLabelSet]
  have hset : insert root (treeLabelSet forestW) = (Finset.univ : Finset W) := by
    rw [← hdecomp]
    exact hfull
  change insert (ι root) (treeLabelSet (ambientLabels ι forest)) = _
  rw [rootedAmbientLocalPortForest_labels_eq_image G hΔ ι hι hT hEdge hTΔ]
  change insert (ι root) ((treeLabelSet forestW).image ι) = _
  rw [← Finset.image_insert, hset]

theorem rootedPlaneForest_numNodes_eq_card_sub_one
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ) (root : W)
    (hn : 0 < Fintype.card W) :
    (rootedPlaneForest hTΔ root
      (fun c => rootedPlaneTree hT hTΔ root c (Fintype.card W - 1))
      (rootedTreeChildList T hTΔ root root)).numNodes =
        Fintype.card W - 1 := by
  have hfull := rootedPlaneTree_labels_card_eq_numNodes hT hTΔ root root
    (Fintype.card W)
  rw [rootedPlaneTree_labels_eq_univ hT hTΔ root] at hfull
  have hcard : (rootedPlaneTree hT hTΔ root root (Fintype.card W)).numNodes =
      Fintype.card W := by simpa using hfull.symm
  have hsucc : Fintype.card W = (Fintype.card W - 1) + 1 := by omega
  rw [hsucc] at hcard
  have hrel :
      (rootedPlaneTree hT hTΔ root root (Fintype.card W - 1 + 1)).numNodes =
        1 + (rootedPlaneForest hTΔ root
          (fun c => rootedPlaneTree hT hTΔ root c (Fintype.card W - 1))
          (rootedTreeChildList T hTΔ root root)).numNodes := by
    simp only [rootedPlaneTree, Tree.numNodes]
    have hfun :
        (Nat.rec (motive := fun _ : ℕ => W → Tree W)
          (fun v => .node v .nil .nil)
          (fun _ prev v => .node v
            (rootedPlaneForest hTΔ root prev
              (rootedTreeChildList T hTΔ root v)) .nil)
          (Fintype.card W - 1)) =
        (fun c => rootedPlaneTree hT hTΔ root c (Fintype.card W - 1)) := by
      funext c
      rfl
    rw [hfun]
    simp [Nat.add_comm]
  rw [hrel] at hcard
  omega

theorem rootedAmbientLocalPortTree_child_valid
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root parent v : W) (incoming : Fin Δ) (k : ℕ)
    (hv : v ∈ rootedTreeChildren T root parent)
    (hincoming : incoming = boundedNeighborPort G hΔ (ι parent)
      ⟨ι v, hEdge (rootedTreeChildAdj hv)⟩) :
    ambientPortValid G hΔ ι (ι parent)
      (rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root v incoming k) := by
  induction k generalizing parent v incoming with
  | zero =>
      simp only [rootedAmbientLocalPortTree]
      rw [hincoming]
      exact ⟨hEdge (rootedTreeChildAdj hv),
        ambientPortNeighbor_spec G hΔ (ι parent)
          (hEdge (rootedTreeChildAdj hv)), trivial, trivial⟩
  | succ k ih =>
      simp only [rootedAmbientLocalPortTree, Nat.rec, ambientPortValid]
      have hvalid : ambientPortValid G hΔ ι (ι v)
          (rootedAmbientPortForest G hΔ ι hι hEdge root v
            (fun c port => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c port k)
            (rootedTreeChildList T hTΔ root v)
            (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc)) := by
        apply rootedAmbientPortForest_valid G hΔ ι hι hEdge root v
        intro c hc
        exact ih v c _
          ((rootedTreeChildList_mem_iff T hTΔ root v c).mp hc) rfl
      rw [hincoming]
      exact ⟨hEdge (rootedTreeChildAdj hv),
        ambientPortNeighbor_spec G hΔ (ι parent)
          (hEdge (rootedTreeChildAdj hv)), hvalid, trivial⟩

theorem rootedAmbientLocalPortTree_valid
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root v : W) (k : ℕ) :
    ambientPortValid G hΔ ι (ι v)
      (rootedAmbientPortForest G hΔ ι hι hEdge root v
        (fun c p => rootedAmbientLocalPortTree G hΔ ι hι hEdge hTΔ root c p k)
        (rootedTreeChildList T hTΔ root v)
        (fun c hc => (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc)) := by
  apply rootedAmbientPortForest_valid G hΔ ι hι hEdge root v
  intro c hc
  refine rootedAmbientLocalPortTree_child_valid G hΔ ι hι hEdge hTΔ
    (root := root) (parent := v) (v := c)
    (incoming := boundedNeighborPort G hΔ (ι v)
      ⟨ι c, hEdge (rootedTreeChildAdj
        ((rootedTreeChildList_mem_iff T hTΔ root v c).mp hc))⟩) k ?_ rfl
  exact (rootedTreeChildList_mem_iff T hTΔ root v c).mp hc

theorem rootedAmbientPortTree_child_valid
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root parent v : W) (incoming : Fin Δ) (k : ℕ)
    (hv : v ∈ rootedTreeChildren T root parent)
    (hincoming : incoming = boundedNeighborPort G hΔ (ι parent)
      ⟨ι v, hEdge (rootedTreeChildAdj hv)⟩) :
    ambientPortValid G hΔ ι (ι parent)
      (rootedAmbientPortTree G hΔ ι hι hEdge root v incoming k) := by
  induction k generalizing parent v incoming with
  | zero =>
      simp only [rootedAmbientPortTree, Nat.rec, ambientPortValid]
      rw [hincoming]
      exact ⟨hEdge (rootedTreeChildAdj hv),
        ambientPortNeighbor_spec G hΔ (ι parent)
          (hEdge (rootedTreeChildAdj hv)), trivial, trivial⟩
  | succ k ih =>
      simp only [rootedAmbientPortTree, Nat.rec, ambientPortValid]
      have hvalid : ambientPortValid G hΔ ι (ι v)
          (rootedAmbientPortForest G hΔ ι hι hEdge root v
            (fun c port => rootedAmbientPortTree G hΔ ι hι hEdge root c port k)
            (rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
            (fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
              root v c).mp hc)) := by
        refine rootedAmbientPortForest_valid G hΔ ι hι hEdge root v
          (fun c port => rootedAmbientPortTree G hΔ ι hι hEdge root c port k)
          (rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
          (fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
            root v c).mp hc) ?_
        · intro c hc
          exact ih (parent := v) (v := c)
            (incoming := boundedNeighborPort G hΔ (ι v)
              ⟨ι c, hEdge (rootedTreeChildAdj
                ((rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
                  root v c).mp hc))⟩)
            ((rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
              root v c).mp hc) rfl
      rw [hincoming]
      exact ⟨hEdge (rootedTreeChildAdj hv),
        ambientPortNeighbor_spec G hΔ (ι parent)
          (hEdge (rootedTreeChildAdj hv)), hvalid, trivial⟩

noncomputable def rootedAmbientRootedTree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root : W) (incoming : Fin Δ) (k : ℕ) : Tree (W × Fin Δ) :=
  .node (root, incoming)
    (rootedAmbientPortForest G hΔ ι hι hEdge root root
      (fun c p => rootedAmbientPortTree G hΔ ι hι hEdge root c p k)
      (rootedTreeAmbientChildList G hΔ ι hι hEdge root root)
      (fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
        root root c).mp hc))
    .nil

theorem rootedAmbientRootedTree_left_valid
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root : W) (incoming : Fin Δ) (k : ℕ) :
    ambientPortValid G hΔ ι (ι root)
      (rootedAmbientPortForest G hΔ ι hι hEdge root root
      (fun c p => rootedAmbientPortTree G hΔ ι hι hEdge root c p k)
      (rootedTreeAmbientChildList G hΔ ι hι hEdge root root)
      (fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
        root root c).mp hc)) := by
  apply rootedAmbientPortForest_valid G hΔ ι hι hEdge root root
  · intro c hc
    exact rootedAmbientPortTree_child_valid G hΔ ι hι hEdge root root c
      (boundedNeighborPort G hΔ (ι root)
        ⟨ι c, hEdge (rootedTreeChildAdj
          ((rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
            root root c).mp hc))⟩) k
      ((rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
            root root c).mp hc) rfl

theorem ambientRootedLabels_eq_of_shape_ports
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι₁ : W₁ → V) (ι₂ : W₂ → V) (z₁ : W₁ × Fin Δ)
    (z₂ : W₂ × Fin Δ) (l₁ : Tree (W₁ × Fin Δ))
    (l₂ : Tree (W₂ × Fin Δ))
    (hshape : (Tree.node z₁ l₁ Tree.nil).map (fun _ => ()) =
      (Tree.node z₂ l₂ Tree.nil).map (fun _ => ()))
    (hports : treePorts (Tree.node z₁ l₁ Tree.nil) =
      treePorts (Tree.node z₂ l₂ Tree.nil))
    (hroot : ι₁ z₁.1 = ι₂ z₂.1)
    (hvalid₁ : ambientPortValid G hΔ ι₁ (ι₁ z₁.1) l₁)
    (hvalid₂ : ambientPortValid G hΔ ι₂ (ι₂ z₂.1) l₂) :
    ambientLabels ι₁ (Tree.node z₁ l₁ Tree.nil) =
      ambientLabels ι₂ (Tree.node z₂ l₂ Tree.nil) := by
  simp only [Tree.map] at hshape
  injection hshape with hz hleft hright
  have hports' : z₁.2 :: treePorts l₁ = z₂.2 :: treePorts l₂ := by
    simpa only [treePorts, treePreorder, List.map_cons, List.map_append,
      List.append_nil] using hports
  have htail : treePorts l₁ = treePorts l₂ := (List.cons.inj hports').2
  have hvalid₂' : ambientPortValid G hΔ ι₂ (ι₁ z₁.1) l₂ := by
    simpa [hroot] using hvalid₂
  have hleft' := ambientLabels_eq_of_shape_ports G hΔ ι₁ ι₂
    (ι₁ z₁.1) l₁ l₂ hleft htail hvalid₁ hvalid₂'
  change Tree.node (ι₁ z₁.1) (ambientLabels ι₁ l₁) Tree.nil =
    Tree.node (ι₂ z₂.1) (ambientLabels ι₂ l₂) Tree.nil
  rw [hroot, hleft']

theorem treePorts_eq_of_treePortCode_eq
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {Δ n : ℕ} (t₁ : Tree (W₁ × Fin Δ)) (t₂ : Tree (W₂ × Fin Δ))
    (hn₁ : t₁.numNodes = n) (hn₂ : t₂.numNodes = n)
    (hcode : treePortCode t₁ n hn₁ = treePortCode t₂ n hn₂) :
    treePorts t₁ = treePorts t₂ := by
  apply List.ext_get
  · rw [treePorts_length, treePorts_length, hn₁, hn₂]
  · intro i hi₁ hi₂
    have hi₁' : i < n := by
      simpa only [treePorts_length, hn₁] using hi₁
    let j : Fin (n + 1 - 1) := ⟨i, by omega⟩
    have hi := congrFun (congrArg Prod.snd hcode) j
    simpa [treePortCode] using hi

theorem ambientRootedLabels_eq_of_treePortCode_eq
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {Δ n : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι₁ : W₁ → V) (ι₂ : W₂ → V)
    (z₁ : W₁ × Fin Δ) (z₂ : W₂ × Fin Δ)
    (l₁ : Tree (W₁ × Fin Δ)) (l₂ : Tree (W₂ × Fin Δ))
    (hn₁ : (Tree.node z₁ l₁ Tree.nil).numNodes = n)
    (hn₂ : (Tree.node z₂ l₂ Tree.nil).numNodes = n)
    (hcode : treePortCode (Tree.node z₁ l₁ Tree.nil) n hn₁ =
      treePortCode (Tree.node z₂ l₂ Tree.nil) n hn₂)
    (hroot : ι₁ z₁.1 = ι₂ z₂.1)
    (hvalid₁ : ambientPortValid G hΔ ι₁ (ι₁ z₁.1) l₁)
    (hvalid₂ : ambientPortValid G hΔ ι₂ (ι₂ z₂.1) l₂) :
    ambientLabels ι₁ (Tree.node z₁ l₁ Tree.nil) =
      ambientLabels ι₂ (Tree.node z₂ l₂ Tree.nil) := by
  apply ambientRootedLabels_eq_of_shape_ports G hΔ ι₁ ι₂ z₁ z₂ l₁ l₂
  · simpa only [treePortCode_shape _ n hn₁, treePortCode_shape _ n hn₂]
      using congrArg (fun c => c.1.down.1) hcode
  · exact treePorts_eq_of_treePortCode_eq _ _ hn₁ hn₂ hcode
  · exact hroot
  · exact hvalid₁
  · exact hvalid₂

theorem ambientChildLabels_eq_of_treePortCode_eq
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {Δ n : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι₁ : W₁ → V) (ι₂ : W₂ → V)
    (parent : V) (l₁ : Tree (W₁ × Fin Δ))
    (l₂ : Tree (W₂ × Fin Δ))
    (hn₁ : l₁.numNodes = n) (hn₂ : l₂.numNodes = n)
    (hcode : treePortCode l₁ n hn₁ = treePortCode l₂ n hn₂)
    (hvalid₁ : ambientPortValid G hΔ ι₁ parent l₁)
    (hvalid₂ : ambientPortValid G hΔ ι₂ parent l₂) :
    ambientLabels ι₁ l₁ = ambientLabels ι₂ l₂ := by
  apply ambientLabels_eq_of_shape_ports G hΔ ι₁ ι₂ parent l₁ l₂
  · simpa only [treePortCode_shape _ n hn₁, treePortCode_shape _ n hn₂]
      using congrArg (fun c => c.1.down.1) hcode
  · exact treePorts_eq_of_treePortCode_eq _ _ hn₁ hn₂ hcode
  · exact hvalid₁
  · exact hvalid₂

noncomputable def rootedAmbientPlaneTree
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W) : W → ℕ → Tree W := fun v k =>
  Nat.rec (motive := fun _ => W → Tree W)
    (fun v => .node v .nil .nil)
    (fun _ prev v => .node v
      (rootedPlaneForest hTΔ root prev (childList root v)) .nil)
    k v

theorem rootedAmbientPlaneTree_labels_eq_rootedPlaneTree
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W)
    (hchildren : ∀ v c, c ∈ childList root v ↔ c ∈ rootedTreeChildren T root v)
    (v : W) (k : ℕ) :
    treeLabelSet (rootedAmbientPlaneTree hTΔ root childList v k) =
      treeLabelSet (rootedPlaneTree hT hTΔ root v k) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
      simp only [rootedAmbientPlaneTree, rootedPlaneTree, Nat.rec, treeLabelSet,
        Finset.union_empty]
      change insert v (treeLabelSet (rootedPlaneForest hTΔ root
          (fun c => rootedAmbientPlaneTree hTΔ root childList c k)
          (childList root v))) =
        insert v (treeLabelSet (rootedPlaneForest hTΔ root
          (fun c => rootedPlaneTree hT hTΔ root c k)
          (rootedTreeChildList T hTΔ root v)))
      congr 1
      apply Finset.ext
      intro x
      rw [rootedPlaneForest_label_mem_iff, rootedPlaneForest_label_mem_iff]
      constructor
      · rintro ⟨c, hc, hxc⟩
        have hc' : c ∈ rootedTreeChildList T hTΔ root v :=
          (rootedTreeChildList_mem_iff T hTΔ root v c).mpr
            ((hchildren v c).mp hc)
        rw [ih c] at hxc
        exact ⟨c, hc', hxc⟩
      · rintro ⟨c, hc, hxc⟩
        have hc' : c ∈ childList root v :=
          (hchildren v c).mpr
            ((rootedTreeChildList_mem_iff T hTΔ root v c).mp hc)
        rw [← ih c] at hxc
        exact ⟨c, hc', hxc⟩

theorem rootedAmbientPlaneTree_preorder_nodup
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W)
    (hchildren : ∀ v c, c ∈ childList root v ↔ c ∈ rootedTreeChildren T root v)
    (hnodup : ∀ v, (childList root v).Nodup)
    (v : W) (k : ℕ) :
    (treePreorder (rootedAmbientPlaneTree hTΔ root childList v k)).Nodup := by
  induction k generalizing v with
  | zero => simp [rootedAmbientPlaneTree, treePreorder]
  | succ k ih =>
      let l := childList root v
      let subtree : W → Tree W := fun u =>
        rootedAmbientPlaneTree hTΔ root childList u k
      have hl : l.Nodup := by
        exact hnodup v
      have hsub : ∀ u, u ∈ l → (treePreorder (subtree u)).Nodup := by
        intro u hu
        exact ih u
      have hdisj : ∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b →
          Disjoint (treeLabelSet (subtree a)) (treeLabelSet (subtree b)) := by
        intro a ha b hb hab
        rw [rootedAmbientPlaneTree_labels_eq_rootedPlaneTree hT hTΔ root
          childList hchildren a k,
          rootedAmbientPlaneTree_labels_eq_rootedPlaneTree hT hTΔ root
            childList hchildren b k]
        exact Finset.disjoint_left.mpr (fun x hxa hxb =>
          rootedPlaneTree_child_labels_disjoint hT hTΔ root v a b x k
            ((hchildren v a).mp ha) ((hchildren v b).mp hb) hab hxa hxb)
      have hforest := rootedPlaneForest_preorder_nodup hTΔ root subtree l
        hl hsub hdisj
      have hroot : v ∉ treePreorder (rootedPlaneForest hTΔ root subtree l) := by
        intro hv
        have hlabel := (treePreorder_mem_iff
          (rootedPlaneForest hTΔ root subtree l) v).mp hv
        obtain ⟨c, hc, hvc⟩ :=
          (rootedPlaneForest_label_mem_iff hTΔ root subtree l v).mp hlabel
        rw [rootedAmbientPlaneTree_labels_eq_rootedPlaneTree hT hTΔ root
          childList hchildren c k] at hvc
        exact rootedPlaneTree_child_labels_not_parent hT hTΔ root v c k
          ((hchildren v c).mp hc) hvc
      change (treePreorder (rootedAmbientPlaneTree hTΔ root childList v (k + 1))).Nodup
      simp only [rootedAmbientPlaneTree, treePreorder]
      apply List.Nodup.cons
      · simpa [subtree, l] using hroot
      · simpa [subtree, l] using hforest

theorem rootedAmbientPlaneTree_labels_card_eq_numNodes
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W)
    (hchildren : ∀ v c, c ∈ childList root v ↔ c ∈ rootedTreeChildren T root v)
    (hnodup : ∀ v, (childList root v).Nodup)
    (v : W) (k : ℕ) :
    (treeLabelSet (rootedAmbientPlaneTree hTΔ root childList v k)).card =
      (rootedAmbientPlaneTree hTΔ root childList v k).numNodes := by
  rw [← treePreorder_toFinset_eq_treeLabelSet]
  rw [List.toFinset_card_of_nodup
    (rootedAmbientPlaneTree_preorder_nodup hT hTΔ root childList hchildren
      hnodup v k)]
  exact treePreorder_length _

theorem rootedAmbientPlaneTree_labels_eq_univ
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W)
    (hchildren : ∀ v c, c ∈ childList root v ↔ c ∈ rootedTreeChildren T root v)
    (hnodup : ∀ v, (childList root v).Nodup)
    (hn : 0 < Fintype.card W) :
    treeLabelSet (rootedAmbientPlaneTree hTΔ root childList root
      (Fintype.card W)) = Finset.univ := by
  rw [rootedAmbientPlaneTree_labels_eq_rootedPlaneTree hT hTΔ root childList
    hchildren root (Fintype.card W)]
  exact rootedPlaneTree_labels_eq_univ hT hTΔ root

theorem rootedAmbientPlaneTree_numNodes_eq_card
    {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {Δ : ℕ}
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (childList : W → W → List W)
    (hchildren : ∀ v c, c ∈ childList root v ↔ c ∈ rootedTreeChildren T root v)
    (hnodup : ∀ v, (childList root v).Nodup)
    (hn : 0 < Fintype.card W) :
    (rootedAmbientPlaneTree hTΔ root childList root (Fintype.card W)).numNodes =
      Fintype.card W := by
  have hcard := rootedAmbientPlaneTree_labels_card_eq_numNodes hT hTΔ root
    childList hchildren hnodup root (Fintype.card W)
  rw [rootedAmbientPlaneTree_labels_eq_univ hT hTΔ root childList hchildren
    hnodup hn] at hcard
  simpa using hcard.symm

theorem rootedAmbientPortTree_proj_eq_ambientPlaneTree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W)
    (v : W) (incoming : Fin Δ) (k : ℕ) :
    (rootedAmbientPortTree G hΔ ι hι hEdge root v incoming k).map Prod.fst =
      rootedAmbientPlaneTree hTΔ root
        (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v) v k := by
  induction k generalizing v incoming with
  | zero => rfl
  | succ k ih =>
      simp only [rootedAmbientPortTree, rootedAmbientPlaneTree, Nat.rec, Tree.map]
      apply congrArg (fun t : Tree W => Tree.node v t Tree.nil)
      apply rootedAmbientPortForest_proj_eq G hΔ ι hι hEdge
        (hTΔ := hTΔ)
        (root := root) (parent := v)
        (subtree := fun c p => rootedAmbientPortTree G hΔ ι hι hEdge root c p k)
        (subtreeW := fun c => rootedAmbientPlaneTree hTΔ root
          (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v) c k)
        (l := rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
        (hmem := fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
          root v c).mp hc)
        (hproj := fun c p => ih c p)

noncomputable def rootedAmbientFullTree
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (root : W) (incoming : Fin Δ) (k : ℕ) : Tree (W × Fin Δ) :=
  rootedAmbientRootedTree G hΔ ι hι hEdge root incoming k

theorem rootedAmbientFullTree_proj_eq
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (incoming : Fin Δ) (k : ℕ) :
    (rootedAmbientFullTree G hΔ ι hι hEdge root incoming k).map Prod.fst =
      rootedAmbientPlaneTree hTΔ root
        (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
        root (k + 1) := by
  simp only [rootedAmbientFullTree, rootedAmbientRootedTree, Tree.map]
  apply congrArg (fun t : Tree W => Tree.node root t Tree.nil)
  apply rootedAmbientPortForest_proj_eq G hΔ ι hι hEdge hTΔ
    (root := root) (parent := root)
    (subtree := fun c p => rootedAmbientPortTree G hΔ ι hι hEdge root c p k)
    (subtreeW := fun c => rootedAmbientPlaneTree hTΔ root
      (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v) c k)
    (l := rootedTreeAmbientChildList G hΔ ι hι hEdge root root)
    (hmem := fun c hc => (rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge
      root root c).mp hc)
    (hproj := fun c p => rootedAmbientPortTree_proj_eq_ambientPlaneTree G hΔ
      ι hι hEdge hTΔ root c p k)

theorem rootedAmbientFullTree_numNodes_eq_card
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι) {T : SimpleGraph W}
    (hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hT : T.IsTree) (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (incoming : Fin Δ) (hn : 0 < Fintype.card W) :
    (rootedAmbientFullTree G hΔ ι hι hEdge root incoming (Fintype.card W - 1)).numNodes =
      Fintype.card W := by
  have hnum := rootedAmbientPlaneTree_numNodes_eq_card hT hTΔ root
    (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
    (fun v c => rootedTreeAmbientChildList_mem_iff G hΔ ι hι hEdge root v c)
    (fun v => rootedTreeAmbientChildList_nodup G hΔ ι hι hEdge root v) hn
  have hp := rootedAmbientFullTree_proj_eq G hΔ ι hι hEdge hTΔ root incoming
    (Fintype.card W - 1)
  have hshape := congrArg Tree.numNodes hp
  have hmap :
      ((rootedAmbientFullTree G hΔ ι hι hEdge root incoming
        (Fintype.card W - 1)).map Prod.fst).numNodes =
        (rootedAmbientFullTree G hΔ ι hι hEdge root incoming
          (Fintype.card W - 1)).numNodes := by
    induction (rootedAmbientFullTree G hΔ ι hι hEdge root incoming
      (Fintype.card W - 1)) <;> simp_all [Tree.map, Tree.numNodes]
  have hshape' :
      (rootedAmbientFullTree G hΔ ι hι hEdge root incoming
        (Fintype.card W - 1)).numNodes =
        (rootedAmbientPlaneTree hTΔ root
          (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hEdge root v)
          root (Fintype.card W - 1 + 1)).numNodes := by
    calc
      _ = ((rootedAmbientFullTree G hΔ ι hι hEdge root incoming
          (Fintype.card W - 1)).map Prod.fst).numNodes :=
        hmap.symm
      _ = _ := hshape
  have hdepth : Fintype.card W - 1 + 1 = Fintype.card W := by omega
  rw [hdepth] at hshape'
  exact hshape'.trans hnum

theorem rootedAmbientFullTree_forest_labels_eq_of_treePortCode_eq
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
      [DecidableEq V] [DecidableEq W₁] [DecidableEq W₂]
    (G : SimpleGraph V) {Δ n : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι₁ : W₁ → V) (ι₂ : W₂ → V)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    {T₁ : SimpleGraph W₁} {T₂ : SimpleGraph W₂}
    (hE₁ : ∀ {x y : W₁}, T₁.Adj x y → G.Adj (ι₁ x) (ι₁ y))
    (hE₂ : ∀ {x y : W₂}, T₂.Adj x y → G.Adj (ι₂ x) (ι₂ y))
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hTΔ₁ : ∀ x : W₁, adjacencyDegree T₁ x ≤ Δ)
    (hTΔ₂ : ∀ x : W₂, adjacencyDegree T₂ x ≤ Δ)
    (root₁ : W₁) (root₂ : W₂) (incoming : Fin Δ)
    (hnum₁ : (rootedAmbientFullTree G hΔ ι₁ hι₁ hE₁ root₁ incoming
      (Fintype.card W₁ - 1)).left.numNodes = n - 1)
    (hnum₂ : (rootedAmbientFullTree G hΔ ι₂ hι₂ hE₂ root₂ incoming
      (Fintype.card W₂ - 1)).left.numNodes = n - 1)
    (hroot : ι₁ root₁ = ι₂ root₂)
    (hcode : treePortCode
        (rootedAmbientFullTree G hΔ ι₁ hι₁ hE₁ root₁ incoming
          (Fintype.card W₁ - 1)).left (n - 1) hnum₁ =
      treePortCode
        (rootedAmbientFullTree G hΔ ι₂ hι₂ hE₂ root₂ incoming
          (Fintype.card W₂ - 1)).left (n - 1) hnum₂) :
    ambientLabels ι₁ (rootedAmbientFullTree G hΔ ι₁ hι₁ hE₁ root₁ incoming
      (Fintype.card W₁ - 1)).left =
      ambientLabels ι₂ (rootedAmbientFullTree G hΔ ι₂ hι₂ hE₂ root₂ incoming
        (Fintype.card W₂ - 1)).left := by
  have hv₁ : ambientPortValid G hΔ ι₁ (ι₁ root₁)
      (rootedAmbientFullTree G hΔ ι₁ hι₁ hE₁ root₁ incoming
        (Fintype.card W₁ - 1)).left := by
    change ambientPortValid G hΔ ι₁ (ι₁ root₁)
      (rootedAmbientPortForest G hΔ ι₁ hι₁ hE₁ root₁ root₁
        (fun c p => rootedAmbientPortTree G hΔ ι₁ hι₁ hE₁ root₁ c p
          (Fintype.card W₁ - 1))
        (rootedTreeAmbientChildList G hΔ ι₁ hι₁ hE₁ root₁ root₁) _)
    exact rootedAmbientRootedTree_left_valid G hΔ ι₁ hι₁ hE₁ root₁ incoming
      (Fintype.card W₁ - 1)
  have hv₂ : ambientPortValid G hΔ ι₂ (ι₂ root₂)
      (rootedAmbientFullTree G hΔ ι₂ hι₂ hE₂ root₂ incoming
        (Fintype.card W₂ - 1)).left := by
    change ambientPortValid G hΔ ι₂ (ι₂ root₂)
      (rootedAmbientPortForest G hΔ ι₂ hι₂ hE₂ root₂ root₂
        (fun c p => rootedAmbientPortTree G hΔ ι₂ hι₂ hE₂ root₂ c p
          (Fintype.card W₂ - 1))
        (rootedTreeAmbientChildList G hΔ ι₂ hι₂ hE₂ root₂ root₂) _)
    exact rootedAmbientRootedTree_left_valid G hΔ ι₂ hι₂ hE₂ root₂ incoming
      (Fintype.card W₂ - 1)
  have hv₂' : ambientPortValid G hΔ ι₂ (ι₁ root₁)
      (rootedAmbientFullTree G hΔ ι₂ hι₂ hE₂ root₂ incoming
        (Fintype.card W₂ - 1)).left := by
    simpa [hroot] using hv₂
  exact ambientChildLabels_eq_of_treePortCode_eq G hΔ ι₁ ι₂
    (ι₁ root₁) _ _ hnum₁ hnum₂ hcode hv₁ hv₂'

theorem rootedAmbientFullTree_carrier_image
    {V W : Type*} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : ∀ x : V, adjacencyDegree G x ≤ Δ)
    (ι : W → V) (hι : Function.Injective ι)
    {T : SimpleGraph W}
    (hE : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (hT : T.IsTree)
    (hTΔ : ∀ x : W, adjacencyDegree T x ≤ Δ)
    (root : W) (incoming : Fin Δ)
    (hroot : (rootedAmbientFullTree G hΔ ι hι hE root incoming
        (Fintype.card W - 1)).numNodes = Fintype.card W) :
    insert (ι root) (treeLabelSet (ambientLabels ι
      (rootedAmbientFullTree G hΔ ι hι hE root incoming
        (Fintype.card W - 1)).left)) =
      (Finset.univ : Finset W).image ι := by
  let full := rootedAmbientFullTree G hΔ ι hι hE root incoming
    (Fintype.card W - 1)
  have hproj : full.map Prod.fst = rootedAmbientPlaneTree hTΔ root
      (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hE root v)
      root (Fintype.card W - 1 + 1) := by
    exact rootedAmbientFullTree_proj_eq G hΔ ι hι hE hTΔ root incoming
      (Fintype.card W - 1)
  have hplane : treeLabelSet (rootedAmbientPlaneTree hTΔ root
      (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hE root v)
      root (Fintype.card W - 1 + 1)) = (Finset.univ : Finset W) := by
    simpa [Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨root⟩)] using
      (rootedAmbientPlaneTree_labels_eq_univ hT hTΔ root
      (fun _ v => rootedTreeAmbientChildList G hΔ ι hι hE root v)
      (fun v c => rootedTreeAmbientChildList_mem_iff G hΔ ι hι hE root v c)
      (fun v => rootedTreeAmbientChildList_nodup G hΔ ι hι hE root v)
      (Fintype.card_pos_iff.mpr ⟨root⟩))
  have hfullproj : treeLabelSet (full.map Prod.fst) =
      (Finset.univ : Finset W) := by
    rw [hproj]
    exact hplane
  have hamb : treeLabelSet (ambientLabels ι full) =
      (Finset.univ : Finset W).image ι := by
    calc
      treeLabelSet (ambientLabels ι full) =
          (treeLabelSet full).image (fun z : W × Fin Δ => ι z.1) := by
            exact treeLabelSet_ambientLabels_image ι full
      _ = ((treeLabelSet full).image Prod.fst).image ι := by
        simp only [Finset.image_image, Function.comp_def]
      _ = (treeLabelSet (full.map Prod.fst)).image ι := by
        rw [treeLabelSet_map_image]
      _ = (Finset.univ : Finset W).image ι := by rw [hfullproj]
  have hsplit : treeLabelSet (ambientLabels ι full) =
      insert (ι root) (treeLabelSet (ambientLabels ι full.left)) := by
    dsimp [full, rootedAmbientFullTree, rootedAmbientRootedTree]
    simp only [ambientLabels, Tree.map, treeLabelSet, Finset.union_empty]
  rw [← hsplit]
  exact hamb

theorem adjacencyDegree_le_of_injective_subgraph
    {V W : Type*} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {T : SimpleGraph W}
    (ι : W → V) (hι : Function.Injective ι)
    (hE : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y))
    (x : W) : adjacencyDegree T x ≤ adjacencyDegree G (ι x) := by
  letI : Fintype {y : W // T.Adj x y} := Fintype.ofFinite _
  letI : Fintype {z : V // G.Adj (ι x) z} := Fintype.ofFinite _
  let f : {y : W // T.Adj x y} → {z : V // G.Adj (ι x) z} :=
    fun y => ⟨ι y.1, hE y.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hι
    exact congrArg Subtype.val hab
  exact Fintype.card_le_of_injective f hf

noncomputable def rootedConnectedSet_chosenTree
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) :
      SimpleGraph (s.1 : Set V) :=
  Classical.choose (rootedConnectedSet_exists_spanningTree s)

theorem rootedConnectedSet_chosenTree_le
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) :
    rootedConnectedSet_chosenTree s ≤ G.induce (s.1 : Set V) := by
  exact (Classical.choose_spec (rootedConnectedSet_exists_spanningTree s)).1

theorem rootedConnectedSet_chosenTree_isTree
    {V : Type u} [Fintype V] {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) :
    (rootedConnectedSet_chosenTree s).IsTree := by
  exact (Classical.choose_spec (rootedConnectedSet_exists_spanningTree s)).2

theorem rootedConnectedSet_chosenTree_degree_le
    {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {root : V} {n Δ : ℕ}
    (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ)
    (s : RootedConnectedSet V G root n) (x : (s.1 : Set V)) :
    adjacencyDegree (rootedConnectedSet_chosenTree s) x ≤ Δ := by
  apply (adjacencyDegree_le_of_injective_subgraph
    (G := G) (T := rootedConnectedSet_chosenTree s)
    (fun z : (s.1 : Set V) => z.1) Subtype.val_injective ?_ x).trans
    (hΔ x.1)
  intro a b hab
  have hsub := rootedConnectedSet_chosenTree_le s hab
  simpa using hsub

noncomputable def rootedConnectedSet_ambientCode
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n Δ : ℕ}
    (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ) (hΔpos : 0 < Δ)
    (s : RootedConnectedSet V G root n) : TraversalCode Δ n := by
  let W := (s.1 : Set V)
  let ι : W → V := Subtype.val
  let T : SimpleGraph W := rootedConnectedSet_chosenTree s
  let r : W := ⟨root, s.2.1⟩
  let incoming : Fin Δ := ⟨0, hΔpos⟩
  have hEdge : ∀ {x y : W}, T.Adj x y → G.Adj (ι x) (ι y) := by
    intro x y hxy
    have hsub := rootedConnectedSet_chosenTree_le s hxy
    simpa [T, ι] using hsub
  let full : Tree (W × Fin Δ) := rootedAmbientFullTree G hΔ ι
    Subtype.val_injective hEdge r incoming
    (Fintype.card W - 1)
  have hcard : Fintype.card W = n := by
    simpa [W] using s.2.2.1
  have hdeg : ∀ x : W, adjacencyDegree T x ≤ Δ := by
    intro x
    simpa [T] using rootedConnectedSet_chosenTree_degree_le hΔ s x
  have htree : T.IsTree := by
    simpa [T] using rootedConnectedSet_chosenTree_isTree s
  have hn : 0 < n := by
    have hspos : 0 < s.1.card := Finset.card_pos.mpr ⟨root, s.2.1⟩
    have hspos' : 0 < Fintype.card W := by
      simpa [W] using hspos
    omega
  have hfull : full.numNodes = n := by
    have hcardpos : 0 < Fintype.card W := by
      simpa [hcard] using hn
    have hnum := rootedAmbientFullTree_numNodes_eq_card G hΔ ι
      Subtype.val_injective hEdge htree hdeg r incoming hcardpos
    simpa [full, hcard] using hnum
  have hforest : full.left.numNodes = n - 1 := by
    have hdecomp : full.numNodes = 1 + full.left.numNodes := by
      simp [full, rootedAmbientFullTree, rootedAmbientRootedTree, Tree.numNodes,
        Nat.add_comm]
    omega
  simpa [Nat.sub_add_cancel hn] using treePortCode full.left (n - 1) hforest

theorem rootedConnectedSet_ambientCode_injective
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n Δ : ℕ}
    (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ) (hΔpos : 0 < Δ) :
    Function.Injective (rootedConnectedSet_ambientCode (root := root) (n := n)
      hΔ hΔpos) := by
  intro s₁ s₂ hcode
  let W₁ := (s₁.1 : Set V)
  let W₂ := (s₂.1 : Set V)
  let ι₁ : W₁ → V := Subtype.val
  let ι₂ : W₂ → V := Subtype.val
  let T₁ : SimpleGraph W₁ := rootedConnectedSet_chosenTree s₁
  let T₂ : SimpleGraph W₂ := rootedConnectedSet_chosenTree s₂
  let r₁ : W₁ := ⟨root, s₁.2.1⟩
  let r₂ : W₂ := ⟨root, s₂.2.1⟩
  let incoming : Fin Δ := ⟨0, hΔpos⟩
  have hn₁ : 0 < n := by
    have hp : 0 < Fintype.card W₁ := by
      simpa [W₁] using (Finset.card_pos.mpr ⟨root, s₁.2.1⟩)
    have hc : Fintype.card W₁ = n := by simpa [W₁] using s₁.2.2.1
    omega
  have hn₂ : 0 < n := by
    have hp : 0 < Fintype.card W₂ := by
      simpa [W₂] using (Finset.card_pos.mpr ⟨root, s₂.2.1⟩)
    have hc : Fintype.card W₂ = n := by simpa [W₂] using s₂.2.2.1
    omega
  have hcard₁ : Fintype.card W₁ = n := by simpa [W₁] using s₁.2.2.1
  have hcard₂ : Fintype.card W₂ = n := by simpa [W₂] using s₂.2.2.1
  have hE₁ : ∀ {x y : W₁}, T₁.Adj x y → G.Adj (ι₁ x) (ι₁ y) := by
    intro x y hxy
    have hs := rootedConnectedSet_chosenTree_le s₁ hxy
    simpa [T₁, ι₁] using hs
  have hE₂ : ∀ {x y : W₂}, T₂.Adj x y → G.Adj (ι₂ x) (ι₂ y) := by
    intro x y hxy
    have hs := rootedConnectedSet_chosenTree_le s₂ hxy
    simpa [T₂, ι₂] using hs
  have hT₁ : T₁.IsTree := by simpa [T₁] using rootedConnectedSet_chosenTree_isTree s₁
  have hT₂ : T₂.IsTree := by simpa [T₂] using rootedConnectedSet_chosenTree_isTree s₂
  have hTΔ₁ : ∀ x : W₁, adjacencyDegree T₁ x ≤ Δ := by
    intro x
    simpa [T₁] using rootedConnectedSet_chosenTree_degree_le hΔ s₁ x
  have hTΔ₂ : ∀ x : W₂, adjacencyDegree T₂ x ≤ Δ := by
    intro x
    simpa [T₂] using rootedConnectedSet_chosenTree_degree_le hΔ s₂ x
  let full₁ : Tree (W₁ × Fin Δ) := rootedAmbientFullTree G hΔ ι₁
    Subtype.val_injective hE₁ r₁ incoming (Fintype.card W₁ - 1)
  let full₂ : Tree (W₂ × Fin Δ) := rootedAmbientFullTree G hΔ ι₂
    Subtype.val_injective hE₂ r₂ incoming (Fintype.card W₂ - 1)
  have hf₁ : full₁.left.numNodes = n - 1 := by
    have hh : full₁.numNodes = n := by
      have hp : 0 < Fintype.card W₁ := by omega
      have q := rootedAmbientFullTree_numNodes_eq_card G hΔ ι₁
        Subtype.val_injective hE₁ hT₁ hTΔ₁ r₁ incoming hp
      simpa [full₁, hcard₁] using q
    have hd : full₁.numNodes = 1 + full₁.left.numNodes := by
      simp [full₁, rootedAmbientFullTree, rootedAmbientRootedTree,
        Tree.numNodes, Nat.add_comm]
    omega
  have hf₂ : full₂.left.numNodes = n - 1 := by
    have hh : full₂.numNodes = n := by
      have hp : 0 < Fintype.card W₂ := by omega
      have q := rootedAmbientFullTree_numNodes_eq_card G hΔ ι₂
        Subtype.val_injective hE₂ hT₂ hTΔ₂ r₂ incoming hp
      simpa [full₂, hcard₂] using q
    have hd : full₂.numNodes = 1 + full₂.left.numNodes := by
      simp [full₂, rootedAmbientFullTree, rootedAmbientRootedTree,
        Tree.numNodes, Nat.add_comm]
    omega
  have hcode' : treePortCode full₁.left (n - 1) hf₁ =
      treePortCode full₂.left (n - 1) hf₂ := by
    simpa [rootedConnectedSet_ambientCode, full₁, full₂, W₁, W₂, T₁, T₂,
      ι₁, ι₂, r₁, r₂, incoming, Nat.sub_add_cancel hn₁,
      Nat.sub_add_cancel hn₂] using hcode
  have hlab : ambientLabels ι₁ full₁.left = ambientLabels ι₂ full₂.left := by
    apply rootedAmbientFullTree_forest_labels_eq_of_treePortCode_eq G hΔ
      ι₁ ι₂ Subtype.val_injective Subtype.val_injective hE₁ hE₂
      hT₁ hT₂ hTΔ₁ hTΔ₂ r₁ r₂ incoming hf₁ hf₂
    · rfl
    · exact hcode'
  have hc₁ := rootedAmbientFullTree_carrier_image G hΔ ι₁ Subtype.val_injective
      hE₁ hT₁ hTΔ₁ r₁ incoming (by
        have hp : 0 < Fintype.card W₁ := by omega
        exact rootedAmbientFullTree_numNodes_eq_card G hΔ ι₁
          Subtype.val_injective hE₁ hT₁ hTΔ₁ r₁ incoming hp)
  have hc₂ := rootedAmbientFullTree_carrier_image G hΔ ι₂ Subtype.val_injective
      hE₂ hT₂ hTΔ₂ r₂ incoming (by
        have hp : 0 < Fintype.card W₂ := by omega
        exact rootedAmbientFullTree_numNodes_eq_card G hΔ ι₂
          Subtype.val_injective hE₂ hT₂ hTΔ₂ r₂ incoming hp)
  have himage : (Finset.univ : Finset W₁).image ι₁ =
      (Finset.univ : Finset W₂).image ι₂ := by
    rw [← hc₁, ← hc₂, hlab]
  have hs₁ : s₁.1 = (Finset.univ : Finset W₁).image ι₁ := by
    ext v
    simp [W₁, ι₁]
  have hs₂ : s₂.1 = (Finset.univ : Finset W₂).image ι₂ := by
    ext v
    simp [W₂, ι₂]
  apply Subtype.ext
  exact hs₁.trans (himage.trans hs₂.symm)

noncomputable def rootedConnectedSet_rootedTraversalEncoding
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n Δ : ℕ}
    (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ) (hΔpos : 0 < Δ) :
    RootedTraversalEncoding V G root Δ n :=
  { degree_le := hΔ
    code := rootedConnectedSet_ambientCode hΔ hΔpos
    injective_code := rootedConnectedSet_ambientCode_injective hΔ hΔpos }

theorem card_rootedConnectedSet_le_of_ambientCode
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n Δ : ℕ}
    (hΔ : ∀ v : V, adjacencyDegree G v ≤ Δ) (hΔpos : 0 < Δ) :
    Fintype.card (RootedConnectedSet V G root n) ≤ (4 * Δ) ^ (n - 1) := by
  exact card_rootedConnectedSet_le
    (rootedConnectedSet_rootedTraversalEncoding hΔ hΔpos)

end Foundation
end RecognitionPhysics.Derivation
