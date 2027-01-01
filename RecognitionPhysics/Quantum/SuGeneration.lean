import Mathlib

namespace RecognitionPhysics
namespace Quantum
namespace SuGeneration

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conjTranspose_lie (A B : Matrix n n ℂ) : ⁅A, B⁆ᴴ = ⁅Bᴴ, Aᴴ⁆ := by
  simp [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

theorem trace_lie (A B : Matrix n n ℂ) : Matrix.trace ⁅A, B⁆ = 0 := by
  rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def su : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA, hB, neg_add]
    · rw [Matrix.trace_add, tA, tB, add_zero]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp
    · simp
  smul_mem' := by
    rintro c A ⟨hA, tA⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, hA, star_trivial, smul_neg]
    · rw [Matrix.trace_smul, tA, smul_zero]
  lie_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_lie, hA, hB]
      simp [Ring.lie_def]
    · exact trace_lie A B

theorem mem_su {A : Matrix n n ℂ} : A ∈ (su : LieSubalgebra ℝ (Matrix n n ℂ)) ↔
    Aᴴ = -A ∧ A.trace = 0 := Iff.rfl

def R (u v : n) : Matrix n n ℂ := single u v 1 + single v u (-1)

def I' (u v : n) : Matrix n n ℂ := single u v Complex.I + single v u Complex.I

def D (u v : n) : Matrix n n ℂ := single u u Complex.I + single v v (-Complex.I)

theorem single_neg' (i j : n) (a : ℂ) : -single i j a = single i j (-a) := by
  ext x y
  simp [single, of_apply]
  split_ifs <;> simp

theorem R_swap (u v : n) : R v u = -R u v := by
  simp [R, neg_add, single_neg']

theorem I'_swap (u v : n) : I' v u = I' u v := by
  simp [I', add_comm]

theorem D_self (u : n) : D u u = 0 := by
  ext x y
  simp [D, single, of_apply]
  split_ifs <;> simp

theorem lie_R_R {u v w : n} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ⁅R u v, R v w⁆ = R u w := by
  simp [R, Ring.lie_def, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne, huv, hvw, huw, huv.symm, hvw.symm, huw.symm,
    sub_eq_add_neg, neg_add, single_neg']
  try abel

theorem lie_R_I' {u v w : n} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ⁅R u v, I' v w⁆ = I' u w := by
  simp [R, I', Ring.lie_def, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne, huv, hvw, huw, huv.symm, hvw.symm, huw.symm,
    sub_eq_add_neg, neg_add, single_neg']
  try abel

theorem lie_I'_I' {u v w : n} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ⁅I' u v, I' v w⁆ = -R u w := by
  simp [R, I', Ring.lie_def, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne, huv, hvw, huw, huv.symm, hvw.symm, huw.symm,
    sub_eq_add_neg, neg_add, single_neg', Complex.I_mul_I]
  try abel

theorem lie_R_I'_same {u v : n} (huv : u ≠ v) :
    ⁅R u v, I' u v⁆ = (2 : ℝ) • D u v := by
  simp [R, I', D, Ring.lie_def, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne, huv, huv.symm, sub_eq_add_neg, neg_add, single_neg',
    smul_add, Matrix.smul_single, Complex.real_smul]
  ext x y
  simp [single, of_apply]
  split_ifs <;> simp <;> ring

theorem lie_R_D {u v w : n} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ⁅R v w, D u v⁆ = I' v w := by
  simp [R, I', D, Ring.lie_def, add_mul, mul_add, single_mul_single_same,
    single_mul_single_of_ne, huv, hvw, huw, huv.symm, hvw.symm, huw.symm,
    sub_eq_add_neg, neg_add, single_neg']
  try abel

theorem lie_R_I'_disjoint {u v u' v' : n} (h1 : u ≠ u') (h2 : u ≠ v') (h3 : v ≠ u')
    (h4 : v ≠ v') : ⁅R u v, I' u' v'⁆ = 0 := by
  simp [R, I', Ring.lie_def, add_mul, mul_add, single_mul_single_of_ne, h1, h2, h3, h4,
    h1.symm, h2.symm, h3.symm, h4.symm]

theorem lie_I'_I'_disjoint {u v u' v' : n} (h1 : u ≠ u') (h2 : u ≠ v') (h3 : v ≠ u')
    (h4 : v ≠ v') : ⁅I' u v, I' u' v'⁆ = 0 := by
  simp [I', Ring.lie_def, add_mul, mul_add, single_mul_single_of_ne, h1, h2, h3, h4,
    h1.symm, h2.symm, h3.symm, h4.symm]

theorem D_mem_of_edges (L : LieSubalgebra ℝ (Matrix n n ℂ)) {u v : n}
    (hR : R u v ∈ L) (hI : I' u v ∈ L) : D u v ∈ L := by
  by_cases huv : u = v
  · subst huv; rw [D_self]; exact L.zero_mem
  · have h := L.lie_mem hR hI
    rw [lie_R_I'_same huv] at h
    have := L.smul_mem (1 / 2 : ℝ) h
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

theorem pair_block_eq (a : ℂ) (u v : n) :
    single u v a + single v u (-(starRingEnd ℂ) a) =
      a.re • R u v + a.im • I' u v := by
  ext x y
  simp only [R, I', Matrix.add_apply, Matrix.smul_apply, single, of_apply,
    Complex.real_smul]
  split_ifs <;> apply Complex.ext <;> simp <;> ring

theorem su_le_of_all_edges (L : LieSubalgebra ℝ (Matrix n n ℂ))
    (hR : ∀ u v : n, u ≠ v → R u v ∈ L) (hI : ∀ u v : n, u ≠ v → I' u v ∈ L) :
    (su : LieSubalgebra ℝ (Matrix n n ℂ)) ≤ L := by
  intro A hA
  obtain ⟨hskew, htr⟩ := (mem_su).1 hA

  have hentry : ∀ u v : n, A v u = -(starRingEnd ℂ) (A u v) := by
    intro u v
    have h := congrFun (congrFun hskew v) u
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    rw [starRingEnd_apply, h, neg_neg]
  have hdiag_re : ∀ u : n, (A u u).re = 0 := by
    intro u
    have h := congrArg Complex.re (hentry u u)
    simp at h
    linarith

  set off : Matrix n n ℂ := fun u v => if u = v then 0 else A u v with hoff
  set dia : Matrix n n ℂ := fun u v => if u = v then A u v else 0 with hdia
  have hsplit : A = off + dia := by
    ext u v
    by_cases h : u = v <;> simp [hoff, hdia, h]
  have hoff_mem : off ∈ L := by
    have hsum : off = ∑ u : n, ∑ v : n, single u v (off u v) :=
      Matrix.matrix_eq_sum_single off
    have hsymm : (∑ u : n, ∑ v : n, single u v (off u v)) =
        ∑ u : n, ∑ v : n, single v u (off v u) := Finset.sum_comm
    have hhalf : off = ∑ u : n, ∑ v : n,
        (1 / 2 : ℝ) • (single u v (off u v) + single v u (off v u)) := by
      have this : (∑ u : n, ∑ v : n, single u v (off u v)) =
          (1 / 2 : ℝ) • ((∑ u : n, ∑ v : n, single u v (off u v)) +
            ∑ u : n, ∑ v : n, single v u (off v u)) := by
        rw [← hsymm, ← two_smul ℝ, smul_smul]; norm_num
      conv_lhs => rw [hsum, this]
      simp only [Finset.smul_sum, smul_add, Finset.sum_add_distrib]
    rw [hhalf]
    refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => ?_
    refine Submodule.smul_mem _ _ ?_
    by_cases huv : u = v
    · subst huv; simp [hoff]
    · have hvu : v ≠ u := fun h => huv h.symm
      have e1 : off u v = A u v := by simp [hoff, huv]
      have e2 : off v u = -(starRingEnd ℂ) (A u v) := by
        simp [hoff, hvu, hentry u v]
      rw [e1, e2, pair_block_eq]
      exact L.add_mem (L.smul_mem _ (hR u v huv)) (L.smul_mem _ (hI u v huv))
  have hdia_mem : dia ∈ L := by
    rcases isEmpty_or_nonempty n with hn | hn
    · have : dia = 0 := by ext u; exact (hn.false u).elim
      rw [this]; exact L.zero_mem
    · obtain ⟨u₀⟩ := hn
      have himsum : ∑ u : n, (A u u).im = 0 := by
        have := congrArg Complex.im htr
        simpa [Matrix.trace, Matrix.diag, Complex.im_sum] using this
      have h1 : dia = ∑ u : n, single u u (A u u) := by
        ext a b
        simp only [hdia, Matrix.sum_apply, single, of_apply]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
          symm
          apply Finset.sum_eq_zero
          intro x _
          rw [if_neg]
          rintro ⟨hx1, hx2⟩
          exact h (hx1.symm.trans hx2)
      have h2 : ∀ u : n, single u u (A u u) = (A u u).im • single u u Complex.I := by
        intro u
        rw [Matrix.smul_single, Complex.real_smul]
        congr 1
        apply Complex.ext <;> simp [hdiag_re u]
      have hD : ∀ u : n, D u u₀ = single u u Complex.I - single u₀ u₀ Complex.I := by
        intro u
        rw [D, sub_eq_add_neg, single_neg']
      have hdia_eq : dia = ∑ u : n, (A u u).im • D u u₀ := by
        rw [h1]
        simp_rw [h2, hD, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, himsum,
          zero_smul, sub_zero]
      rw [hdia_eq]
      refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
      by_cases hu : u = u₀
      · subst hu; rw [D_self]; exact L.zero_mem
      · exact D_mem_of_edges L (hR u u₀ hu) (hI u u₀ hu)
  rw [hsplit]
  exact L.add_mem hoff_mem hdia_mem

theorem edges_of_connected (L : LieSubalgebra ℝ (Matrix n n ℂ)) (adj : n → n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (hR : ∀ u v, adj u v → R u v ∈ L) (hI : ∀ u v, adj u v → I' u v ∈ L)
    (hconn : ∀ u v, u ≠ v → Relation.TransGen adj u v) :
    ∀ u v : n, u ≠ v → R u v ∈ L ∧ I' u v ∈ L := by
  intro u v huv
  have key : ∀ w, Relation.TransGen adj u w → u ≠ w → R u w ∈ L ∧ I' u w ∈ L := by
    intro w h
    induction h with
    | single h => exact fun _ => ⟨hR _ _ h, hI _ _ h⟩
    | @tail v' w hpath hadj ih =>
      intro huw
      by_cases huv' : u = v'
      · subst huv'; exact ⟨hR _ _ hadj, hI _ _ hadj⟩
      · have hv'w : v' ≠ w := fun h => hirr v' (h ▸ hadj)
        obtain ⟨hR1, hI1⟩ := ih huv'
        refine ⟨?_, ?_⟩
        · have := L.lie_mem hR1 (hR _ _ hadj)
          rwa [lie_R_R huv' hv'w huw] at this
        · have := L.lie_mem hR1 (hI _ _ hadj)
          rwa [lie_R_I' huv' hv'w huw] at this
  exact key v (hconn u v huv) huv

theorem su_le_of_connected (L : LieSubalgebra ℝ (Matrix n n ℂ)) (adj : n → n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (hR : ∀ u v, adj u v → R u v ∈ L) (hI : ∀ u v, adj u v → I' u v ∈ L)
    (hconn : ∀ u v, u ≠ v → Relation.TransGen adj u v) :
    (su : LieSubalgebra ℝ (Matrix n n ℂ)) ≤ L :=
  su_le_of_all_edges L
    (fun u v h => (edges_of_connected L adj hirr hR hI hconn u v h).1)
    (fun u v h => (edges_of_connected L adj hirr hR hI hconn u v h).2)

theorem R_of_connected (L : LieSubalgebra ℝ (Matrix n n ℂ)) (adj : n → n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (hR : ∀ u v, adj u v → R u v ∈ L)
    (hconn : ∀ u v, u ≠ v → Relation.TransGen adj u v) :
    ∀ u v : n, u ≠ v → R u v ∈ L := by
  intro u v huv
  have key : ∀ w, Relation.TransGen adj u w → u ≠ w → R u w ∈ L := by
    intro w h
    induction h with
    | single h => exact fun _ => hR _ _ h
    | @tail v' w hpath hadj ih =>
      intro huw
      by_cases huv' : u = v'
      · subst huv'; exact hR _ _ hadj
      · have hv'w : v' ≠ w := fun h => hirr v' (h ▸ hadj)
        have := L.lie_mem (ih huv') (hR _ _ hadj)
        rwa [lie_R_R huv' hv'w huw] at this
  exact key v (hconn u v huv) huv

theorem I'_of_all_R_and_one (L : LieSubalgebra ℝ (Matrix n n ℂ))
    (hR : ∀ u v : n, u ≠ v → R u v ∈ L) {u₀ v₀ : n} (h0 : u₀ ≠ v₀)
    (hI0 : I' u₀ v₀ ∈ L) : ∀ u v : n, u ≠ v → I' u v ∈ L := by
  have from_u₀ : ∀ w, u₀ ≠ w → I' u₀ w ∈ L := by
    intro w hw
    by_cases hwv : w = v₀
    · subst hwv; exact hI0
    · have := L.lie_mem (hR w v₀ hwv) hI0
      rw [← I'_swap u₀ v₀] at this
      rw [lie_R_I' hwv h0.symm (Ne.symm hw)] at this
      rwa [I'_swap] at this
  intro u v huv
  by_cases hu : u = u₀
  · subst hu; exact from_u₀ v huv
  · by_cases hv : v = u₀
    · subst hv; rw [I'_swap]; exact from_u₀ u (Ne.symm hu)
    · have hu₀v : u₀ ≠ v := fun h => hv h.symm
      have := L.lie_mem (hR u u₀ hu) (from_u₀ v hu₀v)
      rwa [lie_R_I' hu hu₀v huv] at this

theorem su_le_of_connected_R (L : LieSubalgebra ℝ (Matrix n n ℂ)) (adj : n → n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (hR : ∀ u v, adj u v → R u v ∈ L)
    (hconn : ∀ u v, u ≠ v → Relation.TransGen adj u v)
    {u₀ v₀ : n} (h0 : u₀ ≠ v₀) (hI0 : I' u₀ v₀ ∈ L) :
    (su : LieSubalgebra ℝ (Matrix n n ℂ)) ≤ L :=
  su_le_of_all_edges L (R_of_connected L adj hirr hR hconn)
    (I'_of_all_R_and_one L (R_of_connected L adj hirr hR hconn) h0 hI0)

theorem R_mem_su {u v : n} (huv : u ≠ v) :
    R u v ∈ (su : LieSubalgebra ℝ (Matrix n n ℂ)) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [R, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.add_apply,
      single, of_apply]
    split_ifs <;> simp_all
  · rw [R, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ huv,
      Matrix.trace_single_eq_of_ne _ _ _ huv.symm, add_zero]

theorem I'_mem_su {u v : n} (huv : u ≠ v) :
    I' u v ∈ (su : LieSubalgebra ℝ (Matrix n n ℂ)) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [I', Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.add_apply,
      single, of_apply]
    split_ifs <;> simp_all
  · rw [I', Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ huv,
      Matrix.trace_single_eq_of_ne _ _ _ huv.symm, add_zero]

end SuGeneration
end Quantum
end RecognitionPhysics
