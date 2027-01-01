import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCCostOnField

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CompletenessIndependence

open ExpLogField

def IsLUBIn (K : Subfield ℝ) (S : Set ℝ) (s : ℝ) : Prop :=
  s ∈ K ∧ (∀ x ∈ S, x ≤ s) ∧ ∀ u ∈ K, (∀ x ∈ S, x ≤ u) → s ≤ u

theorem subfield_not_complete (K : Subfield ℝ) (hK : (K : Set ℝ) ≠ Set.univ) :
    ∃ S : Set ℝ,
      (∀ x ∈ S, x ∈ K)
        ∧ S.Nonempty
        ∧ (∃ b ∈ K, ∀ x ∈ S, x ≤ b)
        ∧ ¬ ∃ s, IsLUBIn K S s := by
  obtain ⟨r, hr⟩ := (Set.ne_univ_iff_exists_notMem _).mp hK
  refine ⟨{x | x ∈ K ∧ x < r}, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hx.1
  · obtain ⟨q, hq⟩ := exists_rat_lt r
    exact ⟨(q : ℝ), SubfieldClass.ratCast_mem K q, hq⟩
  · obtain ⟨q, hq⟩ := exists_rat_gt r
    exact ⟨(q : ℝ), SubfieldClass.ratCast_mem K q, fun x hx => le_of_lt (lt_trans hx.2 hq)⟩
  · rintro ⟨s, hsK, hub, hleast⟩
    rcases lt_trichotomy s r with hlt | heq | hgt
    · obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hlt
      have hqS : (q : ℝ) ∈ {x | x ∈ K ∧ x < r} := ⟨SubfieldClass.ratCast_mem K q, hqr⟩
      exact absurd (hub _ hqS) (not_le.mpr hsq)
    · exact hr (heq ▸ hsK)
    · obtain ⟨q, hrq, hqs⟩ := exists_rat_btwn hgt
      have hqub : ∀ x ∈ {x | x ∈ K ∧ x < r}, x ≤ (q : ℝ) :=
        fun x hx => le_of_lt (lt_trans hx.2 hrq)
      exact absurd (hleast _ (SubfieldClass.ratCast_mem K q) hqub) (not_le.mpr hqs)

theorem countable_subfield_not_complete (K : Subfield ℝ)
    (hc : (K : Set ℝ).Countable) :
    ∃ S : Set ℝ,
      (∀ x ∈ S, x ∈ K)
        ∧ S.Nonempty
        ∧ (∃ b ∈ K, ∀ x ∈ S, x ≤ b)
        ∧ ¬ ∃ s, IsLUBIn K S s := by
  refine subfield_not_complete K ?_
  intro h
  exact Cardinal.not_countable_real (h ▸ hc)

theorem T_not_complete :
    ∃ S : Set ℝ,
      (∀ x ∈ S, x ∈ T)
        ∧ S.Nonempty
        ∧ (∃ b ∈ T, ∀ x ∈ S, x ≤ b)
        ∧ ¬ ∃ s, IsLUBIn T S s :=
  countable_subfield_not_complete T T_countable

theorem real_has_lub (S : Set ℝ) (hne : S.Nonempty) (hbdd : ∃ b, ∀ x ∈ S, x ≤ b) :
    ∃ s, IsLUB S s := by
  obtain ⟨b, hb⟩ := hbdd
  exact Real.exists_isLUB hne ⟨b, fun x hx => hb x hx⟩

theorem completeness_not_forced_by_cost_axioms :
    (∀ x ∈ T, Cost.Jcost x ∈ T)
      ∧ (T : Set ℝ).Countable
      ∧ (∃ S : Set ℝ,
          (∀ x ∈ S, x ∈ T) ∧ S.Nonempty ∧ (∃ b ∈ T, ∀ x ∈ S, x ≤ b)
            ∧ ¬ ∃ s, IsLUBIn T S s)
      ∧ (∀ S : Set ℝ, S.Nonempty → (∃ b, ∀ x ∈ S, x ≤ b) → ∃ s, IsLUB S s) :=
  ⟨fun _ hx => CostOnField.jcost_mem_T hx, T_countable, T_not_complete, real_has_lub⟩

theorem jcost_isCostRequirements : Cost.CostRequirements Cost.Jcost :=
  ⟨fun hx => Cost.Jcost_symm hx, Cost.Jcost_unit0⟩

theorem completeness_not_forced_by_genuine_cost_laws :
    (Cost.Jcost 1 = 0)
      ∧ (∀ x : ℝ, 0 < x → Cost.Jcost x = Cost.Jcost x⁻¹)
      ∧ (∀ x : ℝ, 0 < x → 0 ≤ Cost.Jcost x)
      ∧ (∀ x ∈ T, Cost.Jcost x ∈ T)
      ∧ (T : Set ℝ).Countable
      ∧ (∃ S : Set ℝ,
          (∀ x ∈ S, x ∈ T) ∧ S.Nonempty ∧ (∃ b ∈ T, ∀ x ∈ S, x ≤ b)
            ∧ ¬ ∃ s, IsLUBIn T S s)
      ∧ (∀ S : Set ℝ, S.Nonempty → (∃ b, ∀ x ∈ S, x ≤ b) → ∃ s, IsLUB S s) :=
  ⟨Cost.Jcost_unit0, fun _ hx => Cost.Jcost_symm hx, fun _ hx => Cost.Jcost_nonneg hx,
    fun _ hx => CostOnField.jcost_mem_T hx, T_countable, T_not_complete, real_has_lub⟩

theorem completeness_is_exactly_the_continuum :
    (∀ K : Subfield ℝ, (K : Set ℝ).Countable →
        ∃ S : Set ℝ, (∀ x ∈ S, x ∈ K) ∧ S.Nonempty ∧ (∃ b ∈ K, ∀ x ∈ S, x ≤ b)
          ∧ ¬ ∃ s, IsLUBIn K S s)
      ∧ (∀ S : Set ℝ, S.Nonempty → (∃ b, ∀ x ∈ S, x ≤ b) → ∃ s, IsLUB S s) :=
  ⟨countable_subfield_not_complete, real_has_lub⟩

end CompletenessIndependence
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
