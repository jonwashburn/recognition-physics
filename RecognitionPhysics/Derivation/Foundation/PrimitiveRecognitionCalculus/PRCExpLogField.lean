import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCMinimalField

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace ExpLogField

noncomputable def gens : Set ℝ := {Real.pi, Real.goldenRatio}

theorem gens_finite : gens.Finite := by
  unfold gens
  exact (Set.finite_singleton _).insert _

noncomputable def Sstep (K : Subfield ℝ) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ Real.exp '' (K : Set ℝ) ∪ Real.log '' (K : Set ℝ))

noncomputable def S : ℕ → Subfield ℝ
  | 0 => Subfield.closure gens
  | (n + 1) => Sstep (S n)

theorem S_mono (n : ℕ) : S n ≤ S (n + 1) := by
  have hsub : (S n : Set ℝ) ⊆ (S (n + 1) : Set ℝ) := by
    intro x hx
    have : x ∈ Sstep (S n) := Subfield.subset_closure (Or.inl (Or.inl hx))
    exact this
  exact SetLike.coe_subset_coe.mp hsub

theorem S_monotone : Monotone S := monotone_nat_of_le_succ S_mono

theorem S_directed : Directed (· ≤ ·) S := S_monotone.directed_le

theorem S_countable (n : ℕ) : (S n : Set ℝ).Countable := by
  induction n with
  | zero =>
      show (Subfield.closure gens : Set ℝ).Countable
      exact MinimalField.subfield_closure_countable_of_finite gens_finite
  | succ n ih =>
      have hc :
          ((S n : Set ℝ) ∪ Real.exp '' (S n : Set ℝ) ∪ Real.log '' (S n : Set ℝ)).Countable :=
        (ih.union (ih.image Real.exp)).union (ih.image Real.log)
      exact MinimalField.subfield_closure_countable_of_countable hc

noncomputable def T : Subfield ℝ := ⨆ n, S n

theorem mem_T_iff {x : ℝ} : x ∈ T ↔ ∃ n, x ∈ S n :=
  Subfield.mem_iSup_of_directed S_directed

theorem T_coe : (T : Set ℝ) = ⋃ n, (S n : Set ℝ) :=
  Subfield.coe_iSup_of_directed S_directed

theorem T_countable : (T : Set ℝ).Countable := by
  rw [T_coe]
  exact Set.countable_iUnion S_countable

theorem T_exp_closed {x : ℝ} (hx : x ∈ T) : Real.exp x ∈ T := by
  rw [mem_T_iff] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, ?_⟩
  have : Real.exp x ∈ Sstep (S n) :=
    Subfield.subset_closure (Or.inl (Or.inr ⟨x, hn, rfl⟩))
  exact this

theorem T_log_closed {x : ℝ} (hx : x ∈ T) : Real.log x ∈ T := by
  rw [mem_T_iff] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, ?_⟩
  have : Real.log x ∈ Sstep (S n) :=
    Subfield.subset_closure (Or.inr ⟨x, hn, rfl⟩)
  exact this

theorem pi_mem_T : Real.pi ∈ T :=
  mem_T_iff.mpr ⟨0, Subfield.subset_closure (Set.mem_insert _ _)⟩

theorem phi_mem_T : Real.goldenRatio ∈ T :=
  mem_T_iff.mpr ⟨0, Subfield.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem e_mem_T : Real.exp 1 ∈ T := T_exp_closed (one_mem T)

theorem alphaInv_mem_T : MinimalField.alphaInv ∈ T := by
  have hpi : Real.pi ∈ T := pi_mem_T
  have hphi : Real.goldenRatio ∈ T := phi_mem_T
  have h44 : (44 : ℝ) ∈ T := by exact_mod_cast (natCast_mem T 44)
  have hw8 : MinimalField.w8 ∈ T := by
    unfold MinimalField.w8
    exact_mod_cast (natCast_mem T 4)
  have hlogphi : Real.log Real.goldenRatio ∈ T := T_log_closed hphi
  have harg :
      -(MinimalField.w8) * Real.log Real.goldenRatio / (44 * Real.pi) ∈ T :=
    div_mem (mul_mem (neg_mem hw8) hlogphi) (mul_mem h44 hpi)
  have hexp :
      Real.exp (-(MinimalField.w8) * Real.log Real.goldenRatio / (44 * Real.pi)) ∈ T :=
    T_exp_closed harg
  unfold MinimalField.alphaInv
  exact mul_mem (mul_mem h44 hpi) hexp

theorem T_proper : (T : Set ℝ) ≠ Set.univ := by
  intro h
  exact Cardinal.not_countable_real (h ▸ T_countable)

theorem rs_operations_below_continuum :
    ∃ K : Subfield ℝ,
      (K : Set ℝ).Countable
        ∧ (∀ x ∈ K, Real.exp x ∈ K)
        ∧ (∀ x ∈ K, Real.log x ∈ K)
        ∧ Real.pi ∈ K
        ∧ Real.goldenRatio ∈ K
        ∧ Real.exp 1 ∈ K
        ∧ MinimalField.alphaInv ∈ K
        ∧ (K : Set ℝ) ≠ Set.univ :=
  ⟨T, T_countable, fun _ hx => T_exp_closed hx, fun _ hx => T_log_closed hx,
    pi_mem_T, phi_mem_T, e_mem_T, alphaInv_mem_T, T_proper⟩

end ExpLogField
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
