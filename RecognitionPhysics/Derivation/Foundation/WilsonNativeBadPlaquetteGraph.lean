import RecognitionPhysics.Derivation.Foundation.WilsonNativeClusterTail
import Mathlib.Data.ZMod.Basic

namespace RecognitionPhysics.Derivation
namespace Foundation

open MeasureTheory

universe u
noncomputable section

abbrev PlaquetteSite (N : ℕ) := Fin 4 → ZMod N

structure PeriodicBadPlaquette (N : ℕ) [NeZero N] where
  base : PlaquetteSite N
  face : Fin 6
deriving DecidableEq, Fintype

def plaquetteUnit {N : ℕ} [NeZero N] (d : Fin 4) : PlaquetteSite N :=
  Pi.single d 1

def facePair (f : Fin 6) : Fin 4 × Fin 4 :=
  if f = 0 then (0, 1) else
  if f = 1 then (0, 2) else
  if f = 2 then (0, 3) else
  if f = 3 then (1, 2) else
  if f = 4 then (1, 3) else (2, 3)

def cubePair (d : Fin 4) (r : Fin 3) : Fin 6 :=
  ⟨match d.1 with
    | 0 => match r.1 with | 0 => 3 | 1 => 4 | _ => 5
    | 1 => match r.1 with | 0 => 1 | 1 => 2 | _ => 5
    | 2 => match r.1 with | 0 => 0 | 1 => 2 | _ => 4
    | _ => match r.1 with | 0 => 0 | 1 => 1 | _ => 3,
    by fin_cases d <;> fin_cases r <;> norm_num⟩

def otherDirection (f : Fin 6) (b : Fin 2) : Fin 4 :=
  ⟨match f.1 with
    | 0 => if b = 0 then 2 else 3
    | 1 => if b = 0 then 1 else 3
    | 2 => if b = 0 then 1 else 2
    | 3 => if b = 0 then 0 else 3
    | 4 => if b = 0 then 0 else 2
    | _ => if b = 0 then 0 else 1,
    by fin_cases f <;> fin_cases b <;> norm_num⟩

def parentPair (f : Fin 6) (b : Fin 2) : Fin 3 :=
  ⟨match f.1 with
    | 0 => 0
    | 1 => if b = 0 then 0 else 1
    | 2 => 1
    | 3 => if b = 0 then 0 else 2
    | 4 => if b = 0 then 1 else 2
    | _ => 2,
    by fin_cases f <;> fin_cases b <;> norm_num⟩

theorem cubePair_parentPair (f : Fin 6) (b : Fin 2) :
    cubePair (otherDirection f b) (parentPair f b) = f := by
  fin_cases f <;> fin_cases b <;> decide

def cubeShift (d : Fin 4) (r : Fin 3) : Fin 4 :=
  ⟨match d.1 with
    | 0 => match r.1 with | 0 => 3 | 1 => 2 | _ => 1
    | 1 => match r.1 with | 0 => 3 | 1 => 2 | _ => 0
    | 2 => match r.1 with | 0 => 3 | 1 => 1 | _ => 0
    | _ => match r.1 with | 0 => 2 | 1 => 1 | _ => 0,
    by fin_cases d <;> fin_cases r <;> norm_num⟩

def otherDirectionFlip (f : Fin 6) (b : Fin 2) : Fin 4 :=
  otherDirection f (if b = 0 then 1 else 0)

theorem cubeShift_parent {f : Fin 6} {b : Fin 2} :
    cubeShift (otherDirection f b) (parentPair f b) =
      otherDirectionFlip f b := by
  fin_cases f <;> fin_cases b <;> decide

theorem cube_coordinate_distinct (d : Fin 4) (r : Fin 3) :
    let f := cubePair d r
    let e := cubeShift d r
    let q := facePair f
    d ≠ e ∧ d ≠ q.1 ∧ d ≠ q.2 ∧ e ≠ q.1 ∧ e ≠ q.2 ∧ q.1 ≠ q.2 := by
  fin_cases d <;> fin_cases r <;> decide

theorem cubePair_reverse {f : Fin 6} {d : Fin 4} {r : Fin 3}
    (h : cubePair d r = f) :
    ∃ b : Fin 2, otherDirection f b = d ∧ parentPair f b = r := by
  fin_cases f <;> fin_cases d <;> fin_cases r <;>
    simp [cubePair, otherDirection, parentPair] at h ⊢ <;> aesop

structure PeriodicThreeCube (N : ℕ) [NeZero N] where
  base : PlaquetteSite N
  omitted : Fin 4
deriving DecidableEq, Fintype

theorem PeriodicThreeCube.ext_fields {N : ℕ} [NeZero N]
    {c d : PeriodicThreeCube N} (hbase : c.base = d.base)
    (homitted : c.omitted = d.omitted) : c = d := by
  cases c
  cases d
  simp_all

def cubeFace {N : ℕ} [NeZero N]
    (c : PeriodicThreeCube N) (r : Fin 3 × Fin 2) : PeriodicBadPlaquette N :=
  { base := if r.2 = 0 then c.base else c.base - plaquetteUnit (cubeShift c.omitted r.1)
    face := cubePair c.omitted r.1 }

def parentCube {N : ℕ} [NeZero N]
    (p : PeriodicBadPlaquette N) (b : Fin 2 × Fin 2) : PeriodicThreeCube N :=
  { base := if b.2 = 0 then p.base else
      p.base + plaquetteUnit (otherDirectionFlip p.face b.1)
    omitted := otherDirection p.face b.1 }

theorem cubeFace_parentCube {N : ℕ} [NeZero N]
    (p : PeriodicBadPlaquette N) (b : Fin 2 × Fin 2) :
    cubeFace (parentCube p b) (parentPair p.face b.1, b.2) = p := by
  cases p with
  | mk base face =>
    congr 1
    · rcases b with ⟨a, s⟩
      fin_cases a <;> fin_cases s
      all_goals simp [cubeFace, parentCube, cubeShift_parent, cubePair_parentPair]

def plaquetteInCube {N : ℕ} [NeZero N]
    (p : PeriodicBadPlaquette N) (c : PeriodicThreeCube N) : Prop :=
  ∃ r : Fin 3 × Fin 2, cubeFace c r = p

theorem cube_mem_parentCube {N : ℕ} [NeZero N]
    (p : PeriodicBadPlaquette N) (c : PeriodicThreeCube N)
    (h : plaquetteInCube p c) :
    ∃ b : Fin 2 × Fin 2, c = parentCube p b := by
  cases p with
  | mk base face =>
    cases c with
    | mk cbase omitted =>
      rcases h with ⟨⟨rp, rs⟩, heq⟩
      have hface : cubePair omitted rp = face :=
        congrArg PeriodicBadPlaquette.face heq
      have hbase :
          (if rs = 0 then cbase else cbase - plaquetteUnit (cubeShift omitted rp)) = base :=
        congrArg PeriodicBadPlaquette.base heq
      rcases cubePair_reverse hface with ⟨b, hdir, hr⟩
      have hshift : cubeShift omitted rp = otherDirectionFlip face b := by
        rw [← hdir, ← hr]
        exact cubeShift_parent
      fin_cases rs
      · refine ⟨(b, 0), ?_⟩
        simp at hbase
        apply PeriodicThreeCube.ext_fields <;> simp [parentCube, hdir, hbase]
      · refine ⟨(b, 1), ?_⟩
        simp at hbase
        have hbase' : cbase = base + plaquetteUnit (cubeShift omitted rp) := by
          exact (sub_eq_iff_eq_add).mp hbase
        apply PeriodicThreeCube.ext_fields <;> simp [parentCube, hdir, hshift, hbase']

def plaquetteShareCube {N : ℕ} [NeZero N]
    (p q : PeriodicBadPlaquette N) : Prop :=
  ∃ c : PeriodicThreeCube N,
    plaquetteInCube p c ∧ plaquetteInCube q c ∧ p ≠ q

theorem plaquetteShareCube_symm
    {N : ℕ} [NeZero N] {p q : PeriodicBadPlaquette N} :
    plaquetteShareCube p q → plaquetteShareCube q p := by
  rintro ⟨c, hp, hq, hne⟩
  exact ⟨c, hq, hp, hne.symm⟩

def periodicBadPlaquetteGraph (N : ℕ) [NeZero N] :
    SimpleGraph (PeriodicBadPlaquette N) :=
  SimpleGraph.fromRel plaquetteShareCube

theorem adjacent_shareCube
    {N : ℕ} [NeZero N] {p q : PeriodicBadPlaquette N}
    (h : (periodicBadPlaquetteGraph N).Adj p q) :
    plaquetteShareCube p q := by
  change (SimpleGraph.fromRel plaquetteShareCube).Adj p q at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h with ⟨hne, h | h⟩
  · exact h
  · exact plaquetteShareCube_symm h

abbrev CandidateSlot {N : ℕ} [NeZero N]
    (p : PeriodicBadPlaquette N) :=
  Σ b : (Fin 2 × Fin 2),
    {r : Fin 3 × Fin 2 // cubeFace (parentCube p b) r ≠ p}

theorem card_candidateSlot_le_twenty
    {N : ℕ} [NeZero N] (p : PeriodicBadPlaquette N) :
    Fintype.card (CandidateSlot p) ≤ 20 := by
  classical
  rw [Fintype.card_sigma]
  have hsmall (b : Fin 2 × Fin 2) :
      Fintype.card {r : Fin 3 × Fin 2 //
        cubeFace (parentCube p b) r ≠ p} ≤ 5 := by
    have hlt : Fintype.card {r : Fin 3 × Fin 2 //
        cubeFace (parentCube p b) r ≠ p} < Fintype.card (Fin 3 × Fin 2) := by
      apply Fintype.card_subtype_lt
      intro h
      exact h (cubeFace_parentCube p b)
    have hcard : Fintype.card (Fin 3 × Fin 2) = 6 := by simp [Fintype.card_prod]
    rw [hcard] at hlt
    omega
  calc
    (∑ b : Fin 2 × Fin 2,
        Fintype.card {r : Fin 3 × Fin 2 //
          cubeFace (parentCube p b) r ≠ p}) ≤
        ∑ _b : Fin 2 × Fin 2, 5 :=
      Finset.sum_le_sum (fun b hb => hsmall b)
    _ = 20 := by simp [Fintype.card_prod]

theorem shareCube_candidate
    {N : ℕ} [NeZero N] {p q : PeriodicBadPlaquette N}
    (h : plaquetteShareCube p q) :
    ∃ z : CandidateSlot p,
      cubeFace (parentCube p z.1) z.2 = q := by
  rcases h with ⟨c, hp, hq, hne⟩
  rcases hp with ⟨rp, hrp⟩
  rcases cube_mem_parentCube p c ⟨rp, hrp⟩ with ⟨b, hcb⟩
  rcases hq with ⟨rq, hrq⟩
  refine ⟨⟨b, ⟨rq, ?_⟩⟩, ?_⟩
  · intro hbad
    apply hne
    rw [hcb] at hrq
    exact hbad.symm.trans hrq
  · rw [hcb] at hrq
    exact hrq

noncomputable def neighborSlotEmbedding
    {N : ℕ} [NeZero N] (p : PeriodicBadPlaquette N) :
    {q : PeriodicBadPlaquette N //
      (periodicBadPlaquetteGraph N).Adj p q} ↪ CandidateSlot p := by
  classical
  exact {
    toFun := fun q => Classical.choose (shareCube_candidate
      (adjacent_shareCube q.2))
    inj' := by
      intro q r h
      apply Subtype.ext
      have hq := Classical.choose_spec (shareCube_candidate
        (adjacent_shareCube q.2))
      have hr := Classical.choose_spec (shareCube_candidate
        (adjacent_shareCube r.2))
      exact hq.symm.trans ((congrArg (fun z : CandidateSlot p =>
        cubeFace (parentCube p z.1) z.2) h).trans hr) }

theorem periodicBadPlaquetteGraph_degree_le_twenty
    {N : ℕ} [NeZero N] (p : PeriodicBadPlaquette N) :
    adjacencyDegree (periodicBadPlaquetteGraph N) p ≤ 20 := by
  classical
  letI : Fintype {q : PeriodicBadPlaquette N //
      (periodicBadPlaquetteGraph N).Adj p q} := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective
    (neighborSlotEmbedding p) (neighborSlotEmbedding p).injective
  have hc := card_candidateSlot_le_twenty p
  unfold adjacencyDegree
  simpa only [adjacencyDegree] using h.trans hc

theorem periodicBadPlaquetteGraph_degree_le_twenty_all
    {N : ℕ} [NeZero N] :
    ∀ p : PeriodicBadPlaquette N,
      adjacencyDegree (periodicBadPlaquetteGraph N) p ≤ 20 :=
  fun p => periodicBadPlaquetteGraph_degree_le_twenty p

theorem periodicBadPlaquette_rooted_count
    {N : ℕ} [NeZero N] (root : PeriodicBadPlaquette N) (n : ℕ) :
    Fintype.card (RootedConnectedSet (PeriodicBadPlaquette N)
      (periodicBadPlaquetteGraph N) root n) ≤ 80 ^ (n - 1) := by
  exact degree20_rooted_count (periodicBadPlaquetteGraph_degree_le_twenty_all)

theorem periodicBadPlaquette_component_tail
    {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (root : PeriodicBadPlaquette N) (large : Set Ω)
    (bad : RootedConnectedSet (PeriodicBadPlaquette N)
      (periodicBadPlaquetteGraph N) root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, bad s)
    (hsupport : ∀ s, μ.real (bad s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real large ≤ (80 : ℝ) ^ (n - 1) * ((1 : ℝ) / 125) ^ n := by
  exact degree20_component_tail μ
    periodicBadPlaquetteGraph_degree_le_twenty_all large bad hlarge hsupport

theorem periodicBadPlaquette_component_tail_source_form
    {N : ℕ} [NeZero N] {Ω : Type u} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (root : PeriodicBadPlaquette N) (large : Set Ω)
    (bad : RootedConnectedSet (PeriodicBadPlaquette N)
      (periodicBadPlaquetteGraph N) root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, bad s)
    (hsupport : ∀ s, μ.real (bad s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real large ≤ (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := by
  exact degree20_component_tail_source_form μ
    periodicBadPlaquetteGraph_degree_le_twenty_all hn large bad hlarge hsupport

end
end Foundation
end RecognitionPhysics.Derivation
