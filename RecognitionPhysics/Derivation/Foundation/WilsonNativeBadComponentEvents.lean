import RecognitionPhysics.Derivation.Foundation.WilsonNativeComponentContainment
import RecognitionPhysics.Derivation.Foundation.WilsonNativeDualEdgeGraph

namespace RecognitionPhysics.Derivation
namespace Foundation

open MeasureTheory

universe u v

noncomputable section

def rootBadComponent {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (root : V) (B : Finset V) : Finset V := by
  classical
  exact B.filter (fun v => root ∈ B ∧
    Relation.ReflTransGen (inducedEdge G B) root v)

lemma mem_rootBadComponent_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {B : Finset V} {v : V} :
    v ∈ rootBadComponent G root B ↔
      v ∈ B ∧ root ∈ B ∧
        Relation.ReflTransGen (inducedEdge G B) root v := by
  simp [rootBadComponent]

lemma rootBadComponent_subset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (root : V) (B : Finset V) :
    rootBadComponent G root B ⊆ B := by
  classical
  intro v hv
  exact (Finset.mem_filter.mp hv).1

lemma root_mem_rootBadComponent_iff {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {B : Finset V} :
    root ∈ rootBadComponent G root B ↔ root ∈ B := by
  constructor
  · intro h
    exact rootBadComponent_subset G root B h
  · intro h
    rw [mem_rootBadComponent_iff]
    exact ⟨h, h, Relation.ReflTransGen.refl⟩

lemma rootBadComponent_connected {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {B : Finset V}
    (hroot : root ∈ B) :
    ∀ v, v ∈ rootBadComponent G root B →
      Relation.ReflTransGen
        (inducedEdge G (rootBadComponent G root B)) root v := by
  classical
  intro v hv
  rcases (mem_rootBadComponent_iff.mp hv) with ⟨hvB, _, hpath⟩
  let C := rootBadComponent G root B
  have hmem : ∀ w, Relation.ReflTransGen (inducedEdge G B) root w →
      w ∈ C := by
    intro w hw
    apply Finset.mem_filter.mpr
    constructor
    · induction hw with
      | refl => exact hroot
      | @tail y w hw hedge ih => exact hedge.2.1
    · exact ⟨hroot, hw⟩
  have hpathC : Relation.ReflTransGen (inducedEdge G C) root v := by
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y v hpath hedge ih =>
        have hyC : y ∈ C := hmem y hpath
        have hvBpath : Relation.ReflTransGen (inducedEdge G B) root v :=
          Relation.ReflTransGen.tail hpath hedge
        have hvC : v ∈ C := hmem v hvBpath
        have hyB : y ∈ B := rootBadComponent_subset G root B hyC
        exact Relation.ReflTransGen.trans (ih hyC hyB)
          (Relation.ReflTransGen.single ⟨hyC, hvC, hedge.2.2⟩)
  exact hpathC

def rootBadComponentLarge {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} (G : SimpleGraph V) (root : V)
    (B : Ω → Finset V) (n : ℕ) : Set Ω :=
  {ω | n ≤ (rootBadComponent G root (B ω)).card}

def allBadSubsetEvent {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} (B : Ω → Finset V)
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (s : RootedConnectedSet V G root n) : Set Ω :=
  {ω | s.1 ⊆ B ω}

lemma rootBadComponentLarge_subset_iUnion_allBad
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} {G : SimpleGraph V} {root : V} {n : ℕ}
    (B : Ω → Finset V) (hn : 1 ≤ n) :
    rootBadComponentLarge G root B n ⊆
      ⋃ s : RootedConnectedSet V G root n, allBadSubsetEvent B s := by
  intro ω hω
  have hcard : n ≤ (rootBadComponent G root (B ω)).card := hω
  have hpos : 0 < (rootBadComponent G root (B ω)).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hroot : root ∈ rootBadComponent G root (B ω) := by
    have hmem := (mem_rootBadComponent_iff.mp hv).2.1
    exact root_mem_rootBadComponent_iff.mpr hmem
  have hconn := rootBadComponent_connected
    (G := G) (root := root) (B := B ω)
    ((mem_rootBadComponent_iff.mp hv).2.1)
  obtain ⟨s, hs⟩ := exists_rootedConnectedSubset_of_connected
    (rootBadComponent G root (B ω)) hroot hconn hn hcard
  apply Set.mem_iUnion.mpr ⟨s, ?_⟩
  intro x hx
  exact rootBadComponent_subset G root (B ω) (hs hx)

lemma degree14_rootBadComponent_tail_of_allBad
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 14)
    (B : Ω → Finset V) (hn : 1 ≤ n)
    (hsupport : ∀ s : RootedConnectedSet V G root n,
      μ.real (allBadSubsetEvent B s) ≤ ((1 : ℝ) / 200) ^ n) :
    μ.real (rootBadComponentLarge G root B n) ≤
      (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := by
  exact degree14_component_tail_source_form μ hG hn
    (rootBadComponentLarge G root B n)
    (fun s => allBadSubsetEvent B s)
    (rootBadComponentLarge_subset_iUnion_allBad B hn) hsupport

lemma degree20_rootBadComponent_tail_of_allBad
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20)
    (B : Ω → Finset V) (hn : 1 ≤ n)
    (hsupport : ∀ s : RootedConnectedSet V G root n,
      μ.real (allBadSubsetEvent B s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real (rootBadComponentLarge G root B n) ≤
      (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := by
  exact degree20_component_tail_source_form μ hG hn
    (rootBadComponentLarge G root B n)
    (fun s => allBadSubsetEvent B s)
    (rootBadComponentLarge_subset_iUnion_allBad B hn) hsupport

lemma periodicDualEdge_rootBadComponent_tail_of_allBad
    {N : ℕ} [NeZero N]
    {Ω : Type v} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (root : PeriodicDualEdge N)
    (B : Ω → Finset (PeriodicDualEdge N))
    (hsupport : ∀ s : RootedConnectedSet (PeriodicDualEdge N)
      (periodicDualEdgeGraph N) root n,
      μ.real (allBadSubsetEvent B s) ≤ ((1 : ℝ) / 200) ^ n) :
    μ.real (rootBadComponentLarge (periodicDualEdgeGraph N) root B n) ≤
      (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := by
  exact degree14_rootBadComponent_tail_of_allBad μ
    periodicDualEdgeGraph_degree_le_fourteen_all B hn hsupport

lemma periodicBadPlaquette_rootBadComponent_tail_of_allBad
    {N : ℕ} [NeZero N]
    {Ω : Type v} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (root : PeriodicBadPlaquette N)
    (B : Ω → Finset (PeriodicBadPlaquette N))
    (hsupport : ∀ s : RootedConnectedSet (PeriodicBadPlaquette N)
      (periodicBadPlaquetteGraph N) root n,
      μ.real (allBadSubsetEvent B s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real (rootBadComponentLarge (periodicBadPlaquetteGraph N) root B n) ≤
      (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := by
  exact degree20_rootBadComponent_tail_of_allBad μ
    periodicBadPlaquetteGraph_degree_le_twenty_all B hn hsupport

end
end Foundation
end RecognitionPhysics.Derivation
