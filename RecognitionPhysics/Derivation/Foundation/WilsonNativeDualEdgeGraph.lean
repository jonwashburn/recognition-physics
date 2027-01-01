import RecognitionPhysics.Derivation.Foundation.WilsonNativeClusterTail
import Mathlib.Data.ZMod.Basic

namespace RecognitionPhysics.Derivation
namespace Foundation

open scoped BigOperators
open MeasureTheory

universe u

noncomputable section

local instance (priority := 2000) fintypeOfFinite {α : Type u} [Finite α] : Fintype α :=
  Fintype.ofFinite α

abbrev PeriodicSite (N : ℕ) := Fin 4 → ZMod N

structure PeriodicDualEdge (N : ℕ) [NeZero N] where
  base : PeriodicSite N
  direction : Fin 4
deriving DecidableEq, Fintype

def unitDirection {N : ℕ} [NeZero N] (d : Fin 4) : PeriodicSite N :=
  Pi.single d 1

def PeriodicDualEdge.endpoint {N : ℕ} [NeZero N]
    (e : PeriodicDualEdge N) : PeriodicSite N :=
  e.base + unitDirection e.direction

def PeriodicDualEdge.incoming {N : ℕ} [NeZero N]
    (v : PeriodicSite N) (d : Fin 4) : PeriodicDualEdge N :=
  { base := v - unitDirection d, direction := d }

def edgeIncident {N : ℕ} [NeZero N]
    (v : PeriodicSite N) (e : PeriodicDualEdge N) : Prop :=
  e.base = v ∨ e.endpoint = v

def edgeCandidate {N : ℕ} [NeZero N]
    (v : PeriodicSite N) (p : Fin 2 × Fin 4) : PeriodicDualEdge N :=
  if p.1 = 0 then
    { base := v, direction := p.2 }
  else
    PeriodicDualEdge.incoming v p.2

def edgeIncidentSlot {N : ℕ} [NeZero N]
    (v : PeriodicSite N) (e : PeriodicDualEdge N) : Fin 2 × Fin 4 :=
  if e.base = v then (0, e.direction) else (1, e.direction)

theorem edgeCandidate_incidentSlot_eq
    {N : ℕ} [NeZero N] (v : PeriodicSite N)
    (e : PeriodicDualEdge N) (he : edgeIncident v e) :
    edgeCandidate v (edgeIncidentSlot v e) = e := by
  by_cases hb : e.base = v
  · cases e with
    | mk base direction =>
        simp_all [edgeIncidentSlot, edgeCandidate]
  · have hend : e.endpoint = v := he.resolve_left hb
    simp only [edgeIncidentSlot, hb, edgeCandidate]
    change PeriodicDualEdge.incoming v e.direction = e
    cases e with
    | mk base direction =>
        dsimp [PeriodicDualEdge.incoming]
        congr 1
        rw [← hend]
        dsimp [PeriodicDualEdge.endpoint]
        abel

noncomputable def incidentSlotEmbedding {N : ℕ} [NeZero N]
    (v : PeriodicSite N) :
    {e : PeriodicDualEdge N // edgeIncident v e} ↪ (Fin 2 × Fin 4) := by
  classical
  exact {
    toFun := fun e => edgeIncidentSlot v e.1
    inj' := by
      intro e f h
      apply Subtype.ext
      have he := edgeCandidate_incidentSlot_eq v e.1 e.2
      have hf := edgeCandidate_incidentSlot_eq v f.1 f.2
      exact he.symm.trans ((congrArg (edgeCandidate v) h).trans hf) }

theorem card_incident_le_eight
    {N : ℕ} [NeZero N] (v : PeriodicSite N) :
    Fintype.card {e : PeriodicDualEdge N // edgeIncident v e} ≤ 8 := by
  classical
  letI : Fintype (Fin 2 × Fin 4) := instFintypeProd _ _
  have h := Fintype.card_le_of_injective (incidentSlotEmbedding v)
    (incidentSlotEmbedding v).injective
  simpa using h

noncomputable def incidentExcludingEmbedding {N : ℕ} [NeZero N]
    (v : PeriodicSite N) (f : PeriodicDualEdge N)
    (hf : edgeIncident v f) :
    {e : PeriodicDualEdge N // edgeIncident v e ∧ e ≠ f} ↪
      {p : Fin 2 × Fin 4 // edgeCandidate v p ≠ f} := by
  classical
  exact {
    toFun := fun e => ⟨edgeIncidentSlot v e.1, by
      intro h
      apply e.2.2
      rw [← edgeCandidate_incidentSlot_eq v e.1 e.2.1]
      exact h⟩
    inj' := by
      intro e g h
      apply Subtype.ext
      have he := edgeCandidate_incidentSlot_eq v e.1 e.2.1
      have hg := edgeCandidate_incidentSlot_eq v g.1 g.2.1
      exact he.symm.trans ((congrArg (edgeCandidate v) (congrArg Subtype.val h)).trans hg) }

theorem card_incident_excluding_le_seven
    {N : ℕ} [NeZero N] (v : PeriodicSite N) (f : PeriodicDualEdge N)
    (hf : edgeIncident v f) :
    Fintype.card {e : PeriodicDualEdge N // edgeIncident v e ∧ e ≠ f} ≤ 7 := by
  classical
  let P := Fin 2 × Fin 4
  letI : Fintype P := instFintypeProd _ _
  let T := {p : P // edgeCandidate v p ≠ f}
  have hp : Fintype.card T < Fintype.card P := by
    apply Fintype.card_subtype_lt
    intro h
    exact h (edgeCandidate_incidentSlot_eq v f hf)
  have hemb := Fintype.card_le_of_injective
    (incidentExcludingEmbedding v f hf).toFun
    (incidentExcludingEmbedding v f hf).injective
  have hP : Fintype.card P = 8 := by simp [P]
  have hT : Fintype.card T ≤ 7 := by omega
  exact (Fintype.card_le_of_injective
    (incidentExcludingEmbedding v f hf)
    (incidentExcludingEmbedding v f hf).injective).trans hT

def dualEdgeSharesEndpoint {N : ℕ} [NeZero N]
    (e f : PeriodicDualEdge N) : Prop :=
  e.base = f.base ∨ e.base = f.endpoint ∨
    e.endpoint = f.base ∨ e.endpoint = f.endpoint

def periodicDualEdgeGraph (N : ℕ) [NeZero N] :
    SimpleGraph (PeriodicDualEdge N) :=
  SimpleGraph.fromRel dualEdgeSharesEndpoint

theorem adjacent_shares_one_endpoint
    {N : ℕ} [NeZero N] {f e : PeriodicDualEdge N}
    (h : (periodicDualEdgeGraph N).Adj f e) :
    (edgeIncident f.base e ∧ e ≠ f) ∨
      (edgeIncident f.endpoint e ∧ e ≠ f) := by
  change (SimpleGraph.fromRel dualEdgeSharesEndpoint).Adj f e at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h with ⟨hne, hrel | hrel⟩
  · rcases hrel with h | h | h | h
    · exact Or.inl ⟨Or.inl h.symm, hne.symm⟩
    · exact Or.inl ⟨Or.inr h.symm, hne.symm⟩
    · exact Or.inr ⟨Or.inl h.symm, hne.symm⟩
    · exact Or.inr ⟨Or.inr h.symm, hne.symm⟩
  · rcases hrel with h | h | h | h
    · exact Or.inl ⟨Or.inl h, hne.symm⟩
    · exact Or.inr ⟨Or.inl h, hne.symm⟩
    · exact Or.inl ⟨Or.inr h, hne.symm⟩
    · exact Or.inr ⟨Or.inr h, hne.symm⟩

theorem periodicDualEdgeGraph_degree_le_fourteen
    {N : ℕ} [NeZero N] (f : PeriodicDualEdge N) :
    adjacencyDegree (periodicDualEdgeGraph N) f ≤ 14 := by
  classical
  let p : PeriodicDualEdge N → Prop :=
    fun e => edgeIncident f.base e ∧ e ≠ f
  let q : PeriodicDualEdge N → Prop :=
    fun e => edgeIncident f.endpoint e ∧ e ≠ f
  have hsub : (fun e => (periodicDualEdgeGraph N).Adj f e) ≤
      (fun e => p e ∨ q e) := by
    intro e he
    simpa [p, q] using adjacent_shares_one_endpoint he
  have hmono := Fintype.card_subtype_mono
    (fun e : PeriodicDualEdge N => (periodicDualEdgeGraph N).Adj f e)
    (fun e => p e ∨ q e) hsub
  have hor := Fintype.card_subtype_or p q
  have hp := card_incident_excluding_le_seven f.base f (Or.inl rfl)
  have hq := card_incident_excluding_le_seven f.endpoint f (Or.inr rfl)
  unfold adjacencyDegree
  calc
    Fintype.card {e : PeriodicDualEdge N //
        (periodicDualEdgeGraph N).Adj f e} ≤
        Fintype.card {e : PeriodicDualEdge N // p e ∨ q e} := hmono
    _ ≤ Fintype.card {e : PeriodicDualEdge N // p e} +
        Fintype.card {e : PeriodicDualEdge N // q e} := hor
    _ ≤ 7 + 7 := Nat.add_le_add hp hq
    _ = 14 := by norm_num

theorem periodicDualEdgeGraph_degree_le_fourteen_all
    {N : ℕ} [NeZero N] :
    ∀ f : PeriodicDualEdge N,
      adjacencyDegree (periodicDualEdgeGraph N) f ≤ 14 :=
  fun f => periodicDualEdgeGraph_degree_le_fourteen f

theorem periodicDualEdge_rooted_count
    {N : ℕ} [NeZero N] (root : PeriodicDualEdge N) (n : ℕ) :
    Fintype.card
        (RootedConnectedSet (PeriodicDualEdge N) (periodicDualEdgeGraph N) root n) ≤
      56 ^ (n - 1) := by
  exact degree14_rooted_count (periodicDualEdgeGraph_degree_le_fourteen_all)

theorem periodicDualEdge_component_tail_source_form
    {N : ℕ} [NeZero N]
    {Ω : Type u} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 1 ≤ n)
    (root : PeriodicDualEdge N)
    (large : Set Ω)
    (charged : RootedConnectedSet (PeriodicDualEdge N)
      (periodicDualEdgeGraph N) root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, charged s)
    (hsupport : ∀ s, μ.real (charged s) ≤ ((1 : ℝ) / 200) ^ n) :
    μ.real large ≤ (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := by
  exact degree14_component_tail_source_form μ
    periodicDualEdgeGraph_degree_le_fourteen_all hn large charged hlarge hsupport

end
end Foundation
end RecognitionPhysics.Derivation
