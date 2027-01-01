import RecognitionPhysics.Derivation.Foundation.WilsonNativeBadPlaquetteGraph

namespace RecognitionPhysics.Derivation
namespace Foundation

open MeasureTheory

universe u v

noncomputable section

def inducedEdge {V : Type u} (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.Adj x y

theorem reflTransGen_cross {V : Type u} [Fintype V]
    {G : SimpleGraph V} {S T : Finset V} {root z : V}
    (hTS : T ⊆ S) (hroot : root ∈ T)
    (hpath : Relation.ReflTransGen (inducedEdge G S) root z)
    (hz : z ∈ S) (hzt : z ∉ T) :
    ∃ x y, x ∈ T ∧ y ∈ S ∧ y ∉ T ∧ G.Adj x y := by
  have memS : ∀ {w},
      Relation.ReflTransGen (inducedEdge G S) root w → w ∈ S := by
    intro w hw
    induction hw with
    | refl => exact hTS hroot
    | @tail y w hw hedge ih => exact hedge.2.1
  induction hpath with
  | refl => exact (hzt hroot).elim
  | @tail y z hpath hedge ih =>
      by_cases hy : y ∈ T
      · exact ⟨y, z, hy, hedge.2.1, hzt, hedge.2.2⟩
      · exact ih (memS hpath) hy

theorem exists_rootedConnectedSubset_of_connected
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} (S : Finset V)
    (hroot : root ∈ S)
    (hconn : ∀ v, v ∈ S →
      Relation.ReflTransGen (inducedEdge G S) root v)
    {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ S.card) :
    ∃ s : RootedConnectedSet V G root n, s.1 ⊆ S := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        refine ⟨⟨{root}, ?_⟩, ?_⟩
        · refine ⟨by simp, by simp, ?_⟩
          intro v hv
          have hv' : v = root := by simpa using hv
          subst v
          exact Relation.ReflTransGen.refl
        · intro v hv
          have hv' : v = root := by simpa using hv
          simpa [hv'] using hroot
      · have hnpos : 1 ≤ n := by omega
        have hnle : n ≤ S.card := by omega
        obtain ⟨t, htS⟩ := ih hnpos hnle
        have htc : t.1.card = n := t.2.2.1
        have htroot : root ∈ t.1 := t.2.1
        have hlt : t.1.card < S.card := by omega
        obtain ⟨z, hzS, hzt⟩ : ∃ z, z ∈ S ∧ z ∉ t.1 := by
          by_contra h
          push_neg at h
          have hST : S ⊆ t.1 := by
            intro z hz
            exact h z hz
          have hEq : S = t.1 := Finset.Subset.antisymm hST htS
          have hcardEq : S.card = t.1.card := congrArg Finset.card hEq
          omega
        obtain ⟨x, y, hxt, hyS, hyt, hxy⟩ :=
          reflTransGen_cross htS htroot (hconn z hzS) hzS hzt
        have hty : y ∉ t.1 := hyt
        let U : Finset V := t.1 ∪ {y}
        have hdisj : Disjoint t.1 {y} :=
          Finset.disjoint_singleton_right.mpr hty
        have hUcard : U.card = n + 1 := by
          dsimp [U]
          rw [Finset.card_union_of_disjoint hdisj]
          simp [htc]
        have hUS : U ⊆ S := by
          intro v hv
          simp only [U, Finset.mem_union, Finset.mem_singleton] at hv
          rcases hv with hvt | rfl
          · exact htS hvt
          · exact hyS
        have hmono : ∀ a b, inducedEdge G t.1 a b → inducedEdge G U a b := by
          intro a b hab
          exact ⟨Finset.mem_union_left _ hab.1,
            Finset.mem_union_left _ hab.2.1, hab.2.2⟩
        have hUroot : root ∈ U := Finset.mem_union_left _ htroot
        have hUconn : ∀ v, v ∈ U →
            Relation.ReflTransGen (inducedEdge G U) root v := by
          intro v hv
          simp only [U, Finset.mem_union, Finset.mem_singleton] at hv
          rcases hv with hvt | rfl
          · exact (t.2.2.2 v hvt).mono hmono
          · have htx := (t.2.2.2 x hxt).mono hmono
            exact htx.trans (Relation.ReflTransGen.single
              ⟨Finset.mem_union_left _ hxt,
                Finset.mem_union_right _ (by simp), hxy⟩)
        refine ⟨⟨U, ?_⟩, hUS⟩
        refine ⟨hUroot, hUcard, ?_⟩
        exact hUconn

theorem large_component_subset_iUnion
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v}
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (component : Ω → Finset V)
    (large : Set Ω)
    (hlarge : ∀ ω, ω ∈ large →
      root ∈ component ω ∧ n ≤ (component ω).card ∧
      (∀ v, v ∈ component ω →
        Relation.ReflTransGen (inducedEdge G (component ω)) root v))
    (hn : 1 ≤ n) :
    large ⊆ ⋃ s : RootedConnectedSet V G root n,
      {ω | s.1 ⊆ component ω} := by
  intro ω hω
  obtain ⟨hroot, hcard, hconn⟩ := hlarge ω hω
  obtain ⟨s, hs⟩ := exists_rootedConnectedSubset_of_connected
    (component ω) hroot hconn hn hcard
  exact Set.mem_iUnion.mpr ⟨s, hs⟩

theorem degree20_component_tail_of_large_component
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20)
    (component : Ω → Finset V) (large : Set Ω)
    (hlarge : ∀ ω, ω ∈ large →
      root ∈ component ω ∧ n ≤ (component ω).card ∧
      (∀ v, v ∈ component ω →
        Relation.ReflTransGen (inducedEdge G (component ω)) root v))
    (hn : 1 ≤ n)
    (hsupport : ∀ s : RootedConnectedSet V G root n,
      μ.real {ω | s.1 ⊆ component ω} ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real large ≤ (80 : ℝ) ^ (n - 1) * ((1 : ℝ) / 125) ^ n := by
  apply degree20_component_tail μ hG large
    (fun s : RootedConnectedSet V G root n => {ω | s.1 ⊆ component ω})
    (large_component_subset_iUnion component large hlarge hn)
    hsupport

end
end Foundation
end RecognitionPhysics.Derivation
