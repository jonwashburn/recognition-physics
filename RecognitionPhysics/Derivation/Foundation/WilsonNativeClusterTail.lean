import RecognitionPhysics.Derivation.Foundation.WilsonRootedBinaryEncoder
import Mathlib.MeasureTheory.Measure.Real

namespace RecognitionPhysics.Derivation
namespace Foundation

open MeasureTheory

universe u v

noncomputable section

noncomputable def degree14TraversalEncoding
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (hG : ∀ v : V, adjacencyDegree G v ≤ 14) :
    RootedTraversalEncoding V G root 14 n :=
  rootedConnectedSet_rootedTraversalEncoding hG (by norm_num)

noncomputable def degree20TraversalEncoding
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20) :
    RootedTraversalEncoding V G root 20 n :=
  rootedConnectedSet_rootedTraversalEncoding hG (by norm_num)

theorem degree14_rooted_count
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (hG : ∀ v : V, adjacencyDegree G v ≤ 14) :
    Fintype.card (RootedConnectedSet V G root n) ≤ 56 ^ (n - 1) := by
  exact card_rootedConnectedSet_le_degree14 (degree14TraversalEncoding hG)

theorem degree20_rooted_count
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20) :
    Fintype.card (RootedConnectedSet V G root n) ≤ 80 ^ (n - 1) := by
  exact card_rootedConnectedSet_le_degree20 (degree20TraversalEncoding hG)

theorem measureReal_subset_iUnion_le_card_mul
    {Ω : Type v} [MeasurableSpace Ω] {ρ : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type u} [Fintype ι]
    (large : Set Ω) (events : ι → Set Ω)
    (hlarge : large ⊆ ⋃ i, events i)
    (hprob : ∀ i, μ.real (events i) ≤ ρ) :
    μ.real large ≤ (Fintype.card ι : ℝ) * ρ := by
  have hmono : μ.real large ≤ μ.real (⋃ i, events i) :=
    measureReal_mono hlarge
  have hunion : μ.real (⋃ i, events i) ≤ ∑ i, μ.real (events i) :=
    measureReal_iUnion_fintype_le events
  have hsum : (∑ i, μ.real (events i)) ≤ ∑ _i : ι, ρ := by
    exact Finset.sum_le_sum (fun i hi => hprob i)
  calc
    μ.real large ≤ μ.real (⋃ i, events i) := hmono
    _ ≤ ∑ i, μ.real (events i) := hunion
    _ ≤ ∑ _i : ι, ρ := hsum
    _ = (Fintype.card ι : ℝ) * ρ := by simp [nsmul_eq_mul]

theorem measureReal_subset_iUnion_le_card_mul_nat
    {Ω : Type v} [MeasurableSpace Ω] {q : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type u} [Fintype ι]
    (large : Set Ω) (events : ι → Set Ω)
    (hlarge : large ⊆ ⋃ i, events i)
    (hprob : ∀ i, μ.real (events i) ≤ (q : ℝ)) :
    μ.real large ≤ (Fintype.card ι : ℝ) * q := by
  exact measureReal_subset_iUnion_le_card_mul μ large events hlarge hprob

theorem degree14_component_tail
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 14)
    (large : Set Ω)
    (charged : RootedConnectedSet V G root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, charged s)
    (hsupport : ∀ s, μ.real (charged s) ≤ ((1 : ℝ) / 200) ^ n) :
    μ.real large ≤ (56 : ℝ) ^ (n - 1) * ((1 : ℝ) / 200) ^ n := by
  have hcount := measureReal_subset_iUnion_le_card_mul_nat μ large charged
    hlarge hsupport
  have hcard := degree14_rooted_count hG (root := root) (n := n)
  have hcard' : (Fintype.card (RootedConnectedSet V G root n) : ℝ) ≤
      (56 : ℝ) ^ (n - 1) := by
    exact_mod_cast hcard
  exact hcount.trans (mul_le_mul_of_nonneg_right hcard' (by positivity))

theorem degree14_component_tail_source_form
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 14)
    (hn : 1 ≤ n)
    (large : Set Ω)
    (charged : RootedConnectedSet V G root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, charged s)
    (hsupport : ∀ s, μ.real (charged s) ≤ ((1 : ℝ) / 200) ^ n) :
    μ.real large ≤ (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := by
  have h := degree14_component_tail μ hG large charged hlarge hsupport
  have heq : (56 : ℝ) ^ (n - 1) * ((1 : ℝ) / 200) ^ n =
      (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := by
    rw [show (56 : ℝ) = 200 * (7 / 25) by norm_num]
    have hnpow : ((1 : ℝ) / 200) ^ n =
        ((1 : ℝ) / 200) ^ (n - 1) * ((1 : ℝ) / 200) := by
      calc
        ((1 : ℝ) / 200) ^ n =
            ((1 : ℝ) / 200) ^ ((n - 1) + 1) := by
              congr 1 <;> omega
        _ = ((1 : ℝ) / 200) ^ (n - 1) * ((1 : ℝ) / 200) := by
              simpa using (pow_add ((1 : ℝ) / 200) (n - 1) 1)
    rw [hnpow]
    calc
      (200 * (7 / 25)) ^ (n - 1) *
          (((1 : ℝ) / 200) ^ (n - 1) * ((1 : ℝ) / 200)) =
          ((200 * (7 / 25)) ^ (n - 1) * ((1 : ℝ) / 200) ^ (n - 1)) *
            ((1 : ℝ) / 200) := by ring
      _ = ((200 * (7 / 25)) * ((1 : ℝ) / 200)) ^ (n - 1) *
            ((1 : ℝ) / 200) := by
              rw [← mul_pow]
      _ = (7 / 25) ^ (n - 1) * ((1 : ℝ) / 200) := by norm_num
      _ = (1 : ℝ) / 200 * (7 / 25) ^ (n - 1) := by ring
  calc
    μ.real large ≤ (56 : ℝ) ^ (n - 1) * ((1 : ℝ) / 200) ^ n := h
    _ = (1 : ℝ) / 200 * ((7 : ℝ) / 25) ^ (n - 1) := heq

theorem degree20_component_tail
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20)
    (large : Set Ω)
    (bad : RootedConnectedSet V G root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, bad s)
    (hsupport : ∀ s, μ.real (bad s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real large ≤ (80 : ℝ) ^ (n - 1) * ((1 : ℝ) / 125) ^ n := by
  have hcount := measureReal_subset_iUnion_le_card_mul_nat μ large bad
    hlarge hsupport
  have hcard := degree20_rooted_count hG (root := root) (n := n)
  have hcard' : (Fintype.card (RootedConnectedSet V G root n) : ℝ) ≤
      (80 : ℝ) ^ (n - 1) := by
    exact_mod_cast hcard
  exact hcount.trans (mul_le_mul_of_nonneg_right hcard' (by positivity))

theorem degree20_component_tail_source_form
    {V : Type u} [Fintype V] [DecidableEq V]
    {Ω : Type v} [MeasurableSpace Ω]
    {G : SimpleGraph V} {root : V} {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : ∀ v : V, adjacencyDegree G v ≤ 20)
    (hn : 1 ≤ n)
    (large : Set Ω)
    (bad : RootedConnectedSet V G root n → Set Ω)
    (hlarge : large ⊆ ⋃ s, bad s)
    (hsupport : ∀ s, μ.real (bad s) ≤ ((1 : ℝ) / 125) ^ n) :
    μ.real large ≤ (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := by
  have h := degree20_component_tail μ hG large bad hlarge hsupport
  have heq : (80 : ℝ) ^ (n - 1) * ((1 : ℝ) / 125) ^ n =
      (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := by
    rw [show (80 : ℝ) = 125 * (16 / 25) by norm_num]
    have hnpow : ((1 : ℝ) / 125) ^ n =
        ((1 : ℝ) / 125) ^ (n - 1) * ((1 : ℝ) / 125) := by
      calc
        ((1 : ℝ) / 125) ^ n =
            ((1 : ℝ) / 125) ^ ((n - 1) + 1) := by
              congr 1 <;> omega
        _ = ((1 : ℝ) / 125) ^ (n - 1) * ((1 : ℝ) / 125) := by
              simpa using (pow_add ((1 : ℝ) / 125) (n - 1) 1)
    rw [hnpow]
    calc
      (125 * (16 / 25)) ^ (n - 1) *
          (((1 : ℝ) / 125) ^ (n - 1) * ((1 : ℝ) / 125)) =
          ((125 * (16 / 25)) ^ (n - 1) * ((1 : ℝ) / 125) ^ (n - 1)) *
            ((1 : ℝ) / 125) := by ring
      _ = ((125 * (16 / 25)) * ((1 : ℝ) / 125)) ^ (n - 1) *
            ((1 : ℝ) / 125) := by
              rw [← mul_pow]
      _ = (16 / 25) ^ (n - 1) * ((1 : ℝ) / 125) := by norm_num
      _ = (1 : ℝ) / 125 * (16 / 25) ^ (n - 1) := by ring
  calc
    μ.real large ≤ (80 : ℝ) ^ (n - 1) * ((1 : ℝ) / 125) ^ n := h
    _ = (1 : ℝ) / 125 * ((16 : ℝ) / 25) ^ (n - 1) := heq

end
end Foundation
end RecognitionPhysics.Derivation
