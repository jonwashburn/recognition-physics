/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: Sirui Lu

Adapted from QICLean/Analysis/ConvexHullCompact.lean, commit
5c85eeab2137dd9ec072494fe760dc2c769f2b9d, with namespace and packaging changes.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Set FiniteDimensional Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def baryMap (N : ℕ) (p : (Fin N → ℝ) × (Fin N → E)) : E :=
  ∑ i, p.1 i • p.2 i

omit [FiniteDimensional ℝ E] in
private theorem continuous_baryMap (N : ℕ) : Continuous (baryMap (E := E) N) := by
  unfold baryMap
  fun_prop

theorem compact_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [convexHull_empty]
    exact isCompact_empty
  set N : ℕ := finrank ℝ E + 1 with hN
  set K : Set ((Fin N → ℝ) × (Fin N → E)) :=
    stdSimplex ℝ (Fin N) ×ˢ {g : Fin N → E | ∀ i, g i ∈ s} with hK
  have hKpi : {g : Fin N → E | ∀ i, g i ∈ s} = univ.pi (fun _ : Fin N => s) := by
    ext g
    simp
  have hKcompact : IsCompact K := by
    rw [hK]
    refine (isCompact_stdSimplex (Fin N)).prod ?_
    rw [hKpi]
    exact isCompact_univ_pi fun _ => hs
  suffices h : convexHull ℝ s = baryMap N '' K by
    rw [h]
    exact hKcompact.image (continuous_baryMap N)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hzs, hzindep, hwpos, hwsum, hwx⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ N := by
      calc Fintype.card ι ≤ finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
            AffineIndependent.card_le_finrank_succ hzindep
           _ ≤ finrank ℝ E + 1 := by
             gcongr
             exact (vectorSpan ℝ (Set.range z)).finrank_le
           _ = N := hN.symm
    obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)
    set w' : Fin N → ℝ := Function.extend e w 0 with hw'
    set g' : Fin N → E := Function.extend e z (fun _ => x₀) with hg'
    have hwe : ∀ i, w' (e i) = w i := fun i => e.injective.extend_apply w 0 i
    have hge : ∀ i, g' (e i) = z i := fun i => e.injective.extend_apply z _ i
    have hwoff : ∀ j ∉ Set.range e, w' j = 0 := fun j hj => by
      simp [hw', Function.extend_apply' _ _ _ (by simpa using hj)]
    have hw'mem : w' ∈ stdSimplex ℝ (Fin N) := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hwe]
          exact (hwpos i).le
        · rw [hwoff j hj]
      · rw [← Fintype.sum_of_injective e e.injective w w' (fun j hj => hwoff j hj)
          (fun i => (hwe i).symm), hwsum]
    have hg'mem : ∀ j, g' j ∈ s := by
      intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hge]
        exact hzs ⟨i, rfl⟩
      · simp [hg', Function.extend_apply' _ _ _ (by simpa using hj), hx₀]
    have hval : baryMap N (w', g') = x := by
      unfold baryMap
      have : ∑ j, w' j • g' j = ∑ i, w i • z i := by
        refine (Fintype.sum_of_injective e e.injective (fun i => w i • z i)
          (fun j => w' j • g' j) (fun j hj => ?_) (fun i => ?_)).symm
        · dsimp
          rw [hwoff j hj, zero_smul]
        · dsimp
          rw [hwe, hge]
      rw [this, hwx]
    exact ⟨(w', g'), ⟨hw'mem, hg'mem⟩, hval⟩
  · rintro x ⟨⟨w, g⟩, ⟨hw, hg⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype w g hw.1 hw.2 hg rfl

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
