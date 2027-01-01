import Mathlib
import RecognitionPhysics.Quantum.SuGeneration

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace SuLift

open Matrix RecognitionPhysics.Quantum.SuGeneration

variable {n : Type*} [Fintype n] [DecidableEq n]

def diagI (δ : n → ℝ) : Matrix n n ℂ := Matrix.diagonal fun z => (δ z : ℂ) * Complex.I

theorem lie_diagI_R (δ : n → ℝ) (x y : n) : ⁅diagI δ, R x y⁆ = (δ x - δ y) • I' x y := by
  ext i j
  simp only [diagI, R, I', Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, single, of_apply,
    Complex.real_smul]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> apply Complex.ext <;>
    simp <;> ring

theorem lie_diagI_I' (δ : n → ℝ) (x y : n) :
    ⁅diagI δ, I' x y⁆ = -((δ x - δ y) • R x y) := by
  ext i j
  simp only [diagI, R, I', Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, single,
    of_apply, Complex.real_smul]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> apply Complex.ext <;>
    simp <;> ring

section three

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

def slab (a : α) (b : β) : α × β × γ → ℝ :=
  fun z => if z.1 = a ∧ z.2.1 = b then 1 else 0

def fibre (s : β × γ) : α × β × γ → ℝ :=
  fun z => if z.2 = s then 1 else 0

theorem sum_D_left (a₀ a₁ : α) (b : β) :
    (∑ c : γ, D ((a₀, b, c) : α × β × γ) (a₁, b, c)) =
      diagI (fun z => slab a₀ b z - slab a₁ b z) := by
  ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
  simp only [Matrix.sum_apply, D, Matrix.add_apply, single, of_apply, diagI,
    Matrix.diagonal_apply, slab]
  rw [Finset.sum_eq_single x3 (fun c _ hc => by simp [Prod.ext_iff, hc, Ne.symm hc])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Prod.mk.injEq]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all <;>
    (try push_cast) <;> (try ring)

theorem sum_D_right (s t : β × γ) :
    (∑ a : α, D ((a, s) : α × β × γ) (a, t)) =
      diagI (fun z => fibre s z - fibre t z) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [Matrix.sum_apply, D, Matrix.add_apply, single, of_apply, diagI,
    Matrix.diagonal_apply, fibre]
  rw [Finset.sum_eq_single x1 (fun a _ ha => by simp [Prod.ext_iff, ha, Ne.symm ha])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Prod.mk.injEq]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all <;>
    (try push_cast) <;> (try ring)

variable (L : LieSubalgebra ℝ (Matrix (α × β × γ) (α × β × γ) ℂ))

theorem R_slice_mem
    (hα : ∀ a₀ a₁ : α, ∃ a₂, a₂ ≠ a₀ ∧ a₂ ≠ a₁)
    (hD1 : ∀ p q : α × β, p ≠ q →
      (∑ c : γ, D ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c)) ∈ L)
    (hR2 : ∀ s t : β × γ, s ≠ t → (∑ a : α, R ((a, s) : α × β × γ) (a, t)) ∈ L)
    (a₀ : α) {b b' : β} (hb : b ≠ b') (c c' : γ) :
    R ((a₀, b, c) : α × β × γ) (a₀, b', c') ∈ L := by
  obtain ⟨a₁, ha10, -⟩ := hα a₀ a₀
  obtain ⟨a₂, ha20, ha21⟩ := hα a₀ a₁
  have hst : ((b, c) : β × γ) ≠ (b', c') := fun h => hb (Prod.mk.inj h).1
  have hB := hR2 (b, c) (b', c') hst
  have hΔ1 := hD1 (a₀, b) (a₁, b) (fun h => ha10 (Prod.mk.inj h).1.symm)
  have hΔ2 := hD1 (a₀, b) (a₂, b) (fun h => ha20 (Prod.mk.inj h).1.symm)
  simp only at hΔ1 hΔ2
  rw [sum_D_left] at hΔ1 hΔ2
  have h1 := L.lie_mem hΔ1 hB
  rw [lie_sum] at h1
  simp only [lie_diagI_R, slab, and_true, hb.symm, and_false, if_false, sub_zero,
    sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  have h2 := L.lie_mem hΔ2 h1
  rw [lie_sub, lie_diagI_I', lie_diagI_I'] at h2
  simp only [slab, and_true, hb.symm, and_false, if_false, sub_zero, if_true,
    ha20.symm, Ne.symm ha21, ha10, sub_self, zero_smul, neg_zero, one_smul] at h2
  have := L.neg_mem h2
  rwa [neg_neg] at this

theorem I'_col_mem
    (hβ : ∀ b₀ b₁ : β, ∃ b₂, b₂ ≠ b₀ ∧ b₂ ≠ b₁)
    (hR1 : ∀ p q : α × β, p ≠ q →
      (∑ c : γ, R ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c)) ∈ L)
    (hD2 : ∀ s t : β × γ, s ≠ t → (∑ a : α, D ((a, s) : α × β × γ) (a, t)) ∈ L)
    (a a' : α) {b b' : β} (hb : b ≠ b') (c : γ) :
    I' ((a, b, c) : α × β × γ) (a', b', c) ∈ L ∧
      R ((a, b, c) : α × β × γ) (a', b', c) ∈ L := by
  obtain ⟨b₂, hb20, hb21⟩ := hβ b b'
  have hpq : ((a, b) : α × β) ≠ (a', b') := fun h => hb (Prod.mk.inj h).2
  have hA := hR1 (a, b) (a', b') hpq
  simp only at hA
  have hΔ := hD2 (b, c) (b₂, c) (fun h => hb20 (Prod.mk.inj h).1.symm)
  rw [sum_D_right] at hΔ
  have h1 := L.lie_mem hΔ hA
  rw [lie_sum] at h1
  simp only [lie_diagI_R, fibre, Prod.mk.injEq, hb.symm, false_and, if_false,
    Ne.symm hb20, Ne.symm hb21, sub_zero, true_and, sub_smul, ite_smul, one_smul,
    zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero] at h1
  refine ⟨h1, ?_⟩
  have h2 := L.lie_mem hΔ h1
  rw [lie_diagI_I'] at h2
  simp only [fibre, Prod.mk.injEq, hb.symm, false_and, if_false, Ne.symm hb20,
    Ne.symm hb21, sub_zero, true_and, if_true, one_smul] at h2
  have := L.neg_mem h2
  rwa [neg_neg] at this

def adj (u v : α × β × γ) : Prop := (u.1 = v.1 ∨ u.2.2 = v.2.2) ∧ u.2.1 ≠ v.2.1

theorem adj_irrefl (u : α × β × γ) : ¬ adj u u := fun h => h.2 rfl

theorem adj_connected (hβ : ∀ b₀ b₁ : β, ∃ b₂, b₂ ≠ b₀ ∧ b₂ ≠ b₁) :
    ∀ u v : α × β × γ, u ≠ v → Relation.TransGen adj u v := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ -
  obtain ⟨b₂, hb20, hb21⟩ := hβ b b'
  have h1 : adj ((a, b, c) : α × β × γ) (a, b₂, c') := ⟨Or.inl rfl, Ne.symm hb20⟩
  have h2 : adj ((a, b₂, c') : α × β × γ) (a', b', c') := ⟨Or.inr rfl, hb21⟩
  exact Relation.TransGen.tail (Relation.TransGen.single h1) h2

theorem su_le_of_pair_and_tail
    (hα : ∀ a₀ a₁ : α, ∃ a₂, a₂ ≠ a₀ ∧ a₂ ≠ a₁)
    (hβ : ∀ b₀ b₁ : β, ∃ b₂, b₂ ≠ b₀ ∧ b₂ ≠ b₁)
    (hR1 : ∀ p q : α × β, p ≠ q →
      (∑ c : γ, R ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c)) ∈ L)
    (hD1 : ∀ p q : α × β, p ≠ q →
      (∑ c : γ, D ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c)) ∈ L)
    (hR2 : ∀ s t : β × γ, s ≠ t → (∑ a : α, R ((a, s) : α × β × γ) (a, t)) ∈ L)
    (hD2 : ∀ s t : β × γ, s ≠ t → (∑ a : α, D ((a, s) : α × β × γ) (a, t)) ∈ L)
    (a₀ : α) {b₀ b₁ : β} (hb : b₀ ≠ b₁) (c₀ : γ) :
    (su : LieSubalgebra ℝ (Matrix (α × β × γ) (α × β × γ) ℂ)) ≤ L := by
  refine su_le_of_connected_R L adj adj_irrefl ?_ (adj_connected hβ)
    (u₀ := (a₀, b₀, c₀)) (v₀ := (a₀, b₁, c₀)) (fun h => hb (Prod.mk.inj (Prod.mk.inj h).2).1)
    (I'_col_mem L hβ hR1 hD2 a₀ a₀ hb c₀).1
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h, hb⟩
  simp only at h hb
  rcases h with h | h
  · subst h; exact R_slice_mem L hα hD1 hR2 a hb c c'
  · subst h; exact (I'_col_mem L hβ hR1 hD2 a a' hb c).2

open Kronecker

abbrev assoc : (α × β) × γ ≃ α × β × γ := Equiv.prodAssoc α β γ

theorem kron_one_single (p q : α × β) (x : ℂ) :
    Matrix.reindex (assoc (α := α) (β := β) (γ := γ)) assoc
        (single p q x ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ∑ c : γ, single ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c) x := by
  ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, assoc, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, Matrix.one_apply, single, of_apply, Matrix.sum_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single x3 (fun c _ hc => by simp [hc, Ne.symm hc])
    (fun h => absurd (Finset.mem_univ _) h)]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all

theorem one_kron_single (s t : β × γ) (x : ℂ) :
    (1 : Matrix α α ℂ) ⊗ₖ single s t x =
      ∑ a : α, single ((a, s) : α × β × γ) (a, t) x := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [kroneckerMap_apply, Matrix.one_apply, single, of_apply, Matrix.sum_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single x1 (fun a _ ha => by simp [ha, Ne.symm ha])
    (fun h => absurd (Finset.mem_univ _) h)]
  split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all

theorem kron_one_R (p q : α × β) :
    Matrix.reindex (assoc (α := α) (β := β) (γ := γ)) assoc (R p q ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ∑ c : γ, R ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c) := by
  simp only [R, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.submatrix_add, Pi.add_apply,
    Finset.sum_add_distrib]
  have h1 := kron_one_single (γ := γ) p q (1 : ℂ)
  have h2 := kron_one_single (γ := γ) q p (-1 : ℂ)
  simp only [Matrix.reindex_apply] at h1 h2
  rw [h1, h2]

theorem kron_one_D (p q : α × β) :
    Matrix.reindex (assoc (α := α) (β := β) (γ := γ)) assoc (D p q ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ∑ c : γ, D ((p.1, p.2, c) : α × β × γ) (q.1, q.2, c) := by
  simp only [D, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.submatrix_add, Pi.add_apply,
    Finset.sum_add_distrib]
  have h1 := kron_one_single (γ := γ) p p Complex.I
  have h2 := kron_one_single (γ := γ) q q (-Complex.I)
  simp only [Matrix.reindex_apply] at h1 h2
  rw [h1, h2]

theorem one_kron_R (s t : β × γ) :
    (1 : Matrix α α ℂ) ⊗ₖ R s t = ∑ a : α, R ((a, s) : α × β × γ) (a, t) := by
  simp only [R, Matrix.kronecker_add, Finset.sum_add_distrib, one_kron_single]

theorem one_kron_D (s t : β × γ) :
    (1 : Matrix α α ℂ) ⊗ₖ D s t = ∑ a : α, D ((a, s) : α × β × γ) (a, t) := by
  simp only [D, Matrix.kronecker_add, Finset.sum_add_distrib, one_kron_single]

theorem D_mem_su {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι) :
    D u v ∈ (su : LieSubalgebra ℝ (Matrix ι ι ℂ)) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [D, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.neg_apply, single,
      of_apply]
    split_ifs <;> (try casesm* _ ∧ _) <;> subst_vars <;> simp_all
  · simp only [D, Matrix.trace_add, Matrix.trace_single_eq_same]
    ring

theorem su_le_of_kron_pair_and_tail
    (hα : ∀ a₀ a₁ : α, ∃ a₂, a₂ ≠ a₀ ∧ a₂ ≠ a₁)
    (hβ : ∀ b₀ b₁ : β, ∃ b₂, b₂ ≠ b₀ ∧ b₂ ≠ b₁)
    (hpair : ∀ Y ∈ (su : LieSubalgebra ℝ (Matrix (α × β) (α × β) ℂ)),
      Matrix.reindex (assoc (α := α) (β := β) (γ := γ)) assoc (Y ⊗ₖ (1 : Matrix γ γ ℂ)) ∈ L)
    (htail : ∀ Z ∈ (su : LieSubalgebra ℝ (Matrix (β × γ) (β × γ) ℂ)),
      (1 : Matrix α α ℂ) ⊗ₖ Z ∈ L)
    (a₀ : α) {b₀ b₁ : β} (hb : b₀ ≠ b₁) (c₀ : γ) :
    (su : LieSubalgebra ℝ (Matrix (α × β × γ) (α × β × γ) ℂ)) ≤ L := by
  refine su_le_of_pair_and_tail L hα hβ ?_ ?_ ?_ ?_ a₀ hb c₀
  · intro p q hpq
    rw [← kron_one_R]; exact hpair _ (R_mem_su hpq)
  · intro p q _
    rw [← kron_one_D]; exact hpair _ (D_mem_su p q)
  · intro s t hst
    rw [← one_kron_R]; exact htail _ (R_mem_su hst)
  · intro s t _
    rw [← one_kron_D]; exact htail _ (D_mem_su s t)

end three

end SuLift
end Quantum
end RecognitionPhysics.Derivation
