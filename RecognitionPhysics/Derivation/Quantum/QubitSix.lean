import RecognitionPhysics.Derivation.Quantum.QubitBlock

/-!
# Positive compression of six real moments
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

abbrev Moments := Fin 6 → ℝ

theorem dependence {J : Type} [Fintype J] [Nonempty J] (v : J → Moments)
    (hc : 6 < Fintype.card J) :
    ∃ g : J → ℝ, (∑ j, g j • v j) = 0 ∧ ∃ p, 0 < g p ∧ ∀ i, g i ≤ g p := by
  classical
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp only [Moments,Module.finrank_pi,Fintype.card_fin] at h
    exact hc.not_ge h
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨g,hg,j,hj⟩ := hn
  have h : ∃ w : J → ℝ, (∑ i, w i • v i) = 0 ∧ 0 < w j := by
    rcases lt_or_gt_of_ne hj with h|h
    · exact ⟨fun i => -g i,by simp [hg],neg_pos.mpr h⟩
    · exact ⟨g,hg,h⟩
  obtain ⟨w,hw,hj⟩ := h
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  exact ⟨w,hw,p,hj.trans_le (hp j (Finset.mem_univ _)),fun i => hp i (Finset.mem_univ _)⟩

theorem six_moments {J : Type} [Fintype J] [Nonempty J] (v : J → Moments) :
    ∃ (f : Fin 6 → J) (w : Fin 6 → ℝ), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i • v (f i)) = ∑ j, v j := by
  classical
  suffices h : ∀ n : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I],
      Fintype.card I ≤ n → ∀ u : I → Moments,
      ∃ (f : Fin 6 → I) (w : Fin 6 → ℝ), (∀ i, 0 ≤ w i) ∧
        (∑ i, w i • u (f i)) = ∑ j, u j from
    h (Fintype.card J) J le_rfl v
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I fi hi hn u
    by_cases h : Fintype.card I ≤ 6
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card I ≤ Fintype.card (Fin 6) from by simpa using h)
      let f := Function.invFun e
      let w : Fin 6 → ℝ := fun i => if i ∈ Set.range e then 1 else 0
      refine ⟨f,w,fun i => by unfold w;split <;> norm_num,?_⟩
      have he (j : I) : w (e j) • u (f (e j)) = u j := by
        rw [show f (e j) = j from Function.leftInverse_invFun e.injective j]
        simp [w]
      have hs : (∑ i, w i • u (f i)) =
          ∑ i ∈ Finset.univ.image e, w i • u (f i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hne
        have hx : i ∉ Set.range e := by simpa [Set.mem_range] using hne
        simp only [w, if_neg hx, zero_smul]
      rw [hs,Finset.sum_image e.injective.injOn]
      exact Finset.sum_congr rfl fun j _ => he j
    obtain ⟨g,hg,p,hp,hmax⟩ := dependence u (lt_of_not_ge h)
    let Y := {j : I // j ≠ p}
    have hy : Fintype.card Y = Fintype.card I - 1 := by simp [Y,Fintype.card_subtype_compl]
    haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    let r (i : I) := 1 - (g p)⁻¹ * g i
    have hr (i : I) : 0 ≤ r i :=
      sub_nonneg.mpr ((inv_mul_le_iff₀ hp).mpr (by simpa using hmax i))
    let z (i : I) := r i • u i
    have hz : z p = 0 := by simp [z,r,hp.ne']
    have hs : (∑ i : Y, z i.val) = ∑ i, u i := by
      have hh : (∑ i, z i) = ∑ i, u i := by
        simp only [z,r,sub_smul,one_smul,← smul_smul,Finset.sum_sub_distrib,
          ← Finset.smul_sum,hg,smul_zero,sub_zero]
      rw [←hh,← Finset.sum_subtype (Finset.univ.erase p) (fun i => by simp) z]
      simpa only [hz,zero_add] using Finset.add_sum_erase Finset.univ z (Finset.mem_univ p)
    obtain ⟨f,w,hw,he⟩ := ih (Fintype.card Y) (by omega) Y le_rfl (fun i => z i.val)
    refine ⟨fun i => (f i).val,fun i => w i * r (f i).val,
      fun i => mul_nonneg (hw i) (hr _),?_⟩
    simp only [← smul_smul]
    exact he.trans hs

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
