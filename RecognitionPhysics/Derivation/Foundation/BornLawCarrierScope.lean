import Mathlib
import RecognitionPhysics.Derivation.Foundation.BornLawFromThePass

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace BornLawCarrierScope

open scoped BigOperators
open RecognitionPhysics.Derivation.Foundation.BornLawFromThePass

theorem cauchy_step_is_real {h : ℝ → ℝ} (hadd : CountsAdd h) (hnn : CountsNonneg h)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : h t = t * h 1 :=
  counts_linear hadd hnn ht0 ht1

theorem squared_length_is_about_one_part {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : PassLaw E)
    (hrank : 3 ≤ Module.finrank ℝ E) (c : E) (hc : ‖c‖ ≤ 1) :
    L.count c = ‖c‖ ^ 2 :=
  L.count_eq_sq_norm hrank c hc

theorem finite_reading_quantifies_a_fintype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : PassLaw E)
    {ω : Type*} [Fintype ω] (hrank : 3 ≤ Module.finrank ℝ E) {v : ω → E}
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ))
    (hunit : ‖∑ i, v i‖ = 1) :
    (∀ i, L.count (v i) = ‖v i‖ ^ 2) ∧ ∑ i, L.count (v i) = 1 :=
  L.count_of_reading hrank ho hunit

theorem finite_additivity_is_binary_split_iterated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : PassLaw E)
    {ω : Type*} [Fintype ω] {v : ω → E}
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ)) (hle : ‖∑ i, v i‖ ≤ 1)
    (s : Finset ω) :
    L.count (∑ i ∈ s, v i) = ∑ i ∈ s, L.count (v i) :=
  L.count_sum ho hle s

section Realify

variable {ι : Type} [Fintype ι]

noncomputable def realify (φ : EuclideanSpace ℂ ι) : EuclideanSpace ℝ (ι × Bool) :=
  WithLp.toLp 2 (fun p : ι × Bool => if p.2 then (φ p.1).im else (φ p.1).re)

omit [Fintype ι] in
@[simp] lemma realify_apply (φ : EuclideanSpace ℂ ι) (p : ι × Bool) :
    realify φ p = if p.2 then (φ p.1).im else (φ p.1).re := by
  simp [realify]

lemma realify_add (φ ψ : EuclideanSpace ℂ ι) : realify (φ + ψ) = realify φ + realify ψ := by
  ext p
  obtain ⟨i, b⟩ := p
  cases b <;> simp

lemma realify_real_smul (c : ℝ) (φ : EuclideanSpace ℂ ι) :
    realify ((c : ℂ) • φ) = c • realify φ := by
  ext p
  obtain ⟨i, b⟩ := p
  cases b <;> simp

lemma inner_realify (φ ψ : EuclideanSpace ℂ ι) :
    inner ℝ (realify φ) (realify ψ) = (inner ℂ φ ψ).re := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Complex.re_sum, realify_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma norm_realify (φ : EuclideanSpace ℂ ι) : ‖realify φ‖ = ‖φ‖ := by
  have h : ‖realify φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_realify]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) φ
  calc ‖realify φ‖ = Real.sqrt (‖realify φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖φ‖ ^ 2) := by rw [h]
    _ = ‖φ‖ := Real.sqrt_sq (norm_nonneg _)

lemma realify_finrank_of_two (hcard : 2 ≤ Fintype.card ι) :
    3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (ι × Bool)) := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_bool]
  linarith

theorem phase_turn_not_complex_orthogonal (φ : EuclideanSpace ℂ ι) (hφ : φ ≠ 0) :
    inner ℂ φ (Complex.I • φ) ≠ 0 := by
  rw [inner_smul_right]
  refine mul_ne_zero Complex.I_ne_zero ?_
  intro h0
  exact hφ (inner_self_eq_zero.mp h0)

theorem phase_turn_realifies_orthogonal (φ : EuclideanSpace ℂ ι) :
    inner ℝ (realify φ) (realify (Complex.I • φ)) = 0 := by
  rw [inner_realify, inner_smul_right]
  rw [Complex.mul_re, Complex.I_re, Complex.I_im]
  simp only [zero_mul, one_mul, zero_sub, neg_eq_zero]
  exact inner_self_im (𝕜 := ℂ) φ

theorem count_realify_eq_hermitian_sq (hcard : 2 ≤ Fintype.card ι)
    (L : PassLaw (EuclideanSpace ℝ (ι × Bool)))
    (φ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ ≤ 1) :
    L.count (realify φ) = ‖φ‖ ^ 2 := by
  have hrank := realify_finrank_of_two hcard
  have hle : ‖realify φ‖ ≤ 1 := by rw [norm_realify]; exact hφ
  rw [L.count_eq_sq_norm hrank (realify φ) hle, norm_realify]

end Realify

theorem one_complex_configuration_is_two_real_directions :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 × Bool)) = 2 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem two_complex_configurations_are_load_bearing :
    ¬ 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 × Bool)) := by
  rw [one_complex_configuration_is_two_real_directions]
  norm_num

section Countable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma orthogonal_linearIndependent {α : Type*} {v : α → E}
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ))
    {s : Finset α} (hs : ∀ i ∈ s, v i ≠ 0) :
    LinearIndependent ℝ (fun i : s => v i.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg i
  have hinner : inner ℝ (v i.1) (∑ j : s, g j • v j.1) = 0 := by
    rw [hg, inner_zero_right]
  have hdiag : inner ℝ (v i.1) (∑ j : s, g j • v j.1) = g i * ‖v i.1‖ ^ 2 := by
    rw [inner_sum]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      rw [inner_smul_right, ho i.1 j.1 (Subtype.coe_ne_coe.mpr hji.symm), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
    · rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : ‖v i.1‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hs i.1 i.2))
  rw [hdiag] at hinner
  exact (mul_eq_zero.mp hinner).resolve_right hsq

theorem countable_orthogonal_finite_support [FiniteDimensional ℝ E]
    (v : ℕ → E) (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ)) :
    Set.Finite {n : ℕ | v n ≠ 0} := by
  classical
  by_contra hinf
  let n := Module.finrank ℝ E + 1
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Set.Infinite.exists_subset_card_eq (s := {k : ℕ | v k ≠ 0}) hinf n
  have hs_nz : ∀ i ∈ s, v i ≠ 0 := fun i hi => hs_sub hi
  have hli := orthogonal_linearIndependent (v := v) ho (s := s) hs_nz
  have hspan := finrank_span_eq_card hli
  have hle := Submodule.finrank_le (Submodule.span ℝ (Set.range (fun i : ↥s => v i.1)))
  have : Fintype.card {x // x ∈ s} ≤ Module.finrank ℝ E := by
    rw [← hspan]
    exact hle
  have hcard : s.card ≤ Module.finrank ℝ E := by
    simpa [Fintype.card_coe] using this
  rw [hs_card] at hcard
  exact Nat.not_succ_le_self (Module.finrank ℝ E) hcard

theorem finite_dimensionality_is_load_bearing [FiniteDimensional ℝ E]
    (v : ℕ → E) (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ))
    (hinf : Set.Infinite {n : ℕ | v n ≠ 0}) : False :=
  hinf (countable_orthogonal_finite_support v ho)

theorem count_of_countable_reading [FiniteDimensional ℝ E] (L : PassLaw E)
    (hrank : 3 ≤ Module.finrank ℝ E) (v : ℕ → E)
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (0:ℝ))
    (hunit : ‖∑ n ∈ (countable_orthogonal_finite_support v ho).toFinset, v n‖ = 1) :
    (∀ n, L.count (v n) = ‖v n‖ ^ 2) ∧
      ∑ n ∈ (countable_orthogonal_finite_support v ho).toFinset, L.count (v n) = 1 := by
  classical
  set s := (countable_orthogonal_finite_support v ho).toFinset with hs
  have ho' : ∀ i j : s, i ≠ j → inner ℝ (v i.1) (v j.1) = (0:ℝ) := by
    intro i j hij
    exact ho i.1 j.1 (Subtype.coe_ne_coe.mpr hij)
  have hsum : (∑ i : s, v i.1) = ∑ n ∈ s, v n := by
    simp [Finset.univ_eq_attach, Finset.sum_attach]
  have hunit' : ‖∑ i : s, v i.1‖ = 1 := by rw [hsum]; exact hunit
  obtain ⟨hpart, htot⟩ := L.count_of_reading (ω := s) hrank ho' hunit'
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn : n ∈ s
    · simpa using hpart ⟨n, hn⟩
    · have h0 : v n = 0 := by
        have : n ∉ (countable_orthogonal_finite_support v ho).toFinset := by
          rwa [hs] at hn
        rw [Set.Finite.mem_toFinset] at this
        simpa [Set.mem_setOf_eq] using this
      have hle : ‖v n‖ ≤ 1 := by rw [h0, norm_zero]; exact zero_le_one
      exact L.count_eq_sq_norm hrank (v n) hle
  · rw [← Finset.sum_attach s (fun n => L.count (v n))]
    simpa [Finset.univ_eq_attach] using htot

end Countable

end BornLawCarrierScope
end Foundation
end RecognitionPhysics.Derivation
