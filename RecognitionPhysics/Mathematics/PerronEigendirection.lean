import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.NumberTheory.Real.Irrational

namespace RecognitionPhysics
namespace Mathematics
namespace PerronEigendirection

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

theorem mulVec_pos_of_pos_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j)
    {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hne : u ≠ 0) (i : n) :
    0 < (A *ᵥ u) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hjpos : 0 < u j := lt_of_le_of_ne (hu j) (Ne.symm hj)
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hu k))
    ⟨j, Finset.mem_univ j, mul_pos (hA i j) hjpos⟩

theorem eq_zero_of_nonneg_eigen_of_zero_entry {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j)
    {lam : ℝ} {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hAu : A *ᵥ u = lam • u)
    {k : n} (hk : u k = 0) : u = 0 := by
  by_contra hne
  have hpos : 0 < (A *ᵥ u) k := mulVec_pos_of_pos_of_nonneg hA hu hne k
  rw [hAu] at hpos
  simp [hk] at hpos

theorem exists_smul_eq_of_pos [Nonempty n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j)
    {lam : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    {w : n → ℝ} (hAw : A *ᵥ w = lam • w) :
    ∃ t : ℝ, w = t • v := by
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => w i / v i)
  set t : ℝ := w k / v k with ht
  refine ⟨t, ?_⟩
  set u : n → ℝ := t • v - w with hu_def
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i
    have h := hk i
    have : w i / v i * v i ≤ t * v i := by
      exact mul_le_mul_of_nonneg_right h (hv i).le
    rw [div_mul_cancel₀ _ (ne_of_gt (hv i))] at this
    simp only [hu_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hu_zero : u k = 0 := by
    have hvk : v k ≠ 0 := ne_of_gt (hv k)
    simp only [hu_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht]
    rw [div_mul_cancel₀ _ hvk, sub_self]
  have hu_eigen : A *ᵥ u = lam • u := by
    simp only [hu_def, mulVec_sub, mulVec_smul, hAv, hAw, smul_sub, smul_comm t lam v]
  have : u = 0 := eq_zero_of_nonneg_eigen_of_zero_entry hA hu_nonneg hu_eigen hu_zero
  have := sub_eq_zero.mp (by simpa [hu_def] using this)
  exact this.symm

theorem mulVec_pow_eq {A : Matrix n n ℝ} {lam : ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = lam • x) : ∀ k : ℕ, (A ^ k) *ᵥ x = (lam ^ k) • x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, ← mulVec_mulVec, hx, mulVec_smul, ih, smul_smul, mul_comm]

theorem exists_smul_eq_of_primitive [Nonempty n] {A : Matrix n n ℝ} {m : ℕ}
    (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    {w : n → ℝ} (hAw : A *ᵥ w = lam • w) :
    ∃ t : ℝ, w = t • v :=
  exists_smul_eq_of_pos hAm hv (mulVec_pow_eq hAv m) (mulVec_pow_eq hAw m)

theorem eigen_cross_eq_of_primitive [Nonempty n] {A : Matrix n n ℝ} {m : ℕ}
    (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    {w : n → ℝ} (hAw : A *ᵥ w = lam • w) (i j : n) :
    w i * v j = w j * v i := by
  obtain ⟨t, ht⟩ := exists_smul_eq_of_primitive hAm hv hAv hAw
  subst ht
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem adjugate_mem_of_mem (K : Subfield ℝ) {B : Matrix n n ℝ}
    (hBK : ∀ i j, B i j ∈ K) (i j : n) : adjugate B i j ∈ K := by
  classical
  set BK : Matrix n n K := Matrix.of fun i j => (⟨B i j, hBK i j⟩ : K) with hBK_def
  have hmap : BK.map (K.subtype : K →+* ℝ) = B := by
    ext i j
    simp [hBK_def]
  have hadj := RingHom.map_adjugate (K.subtype : K →+* ℝ) BK
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hmap] at hadj
  rw [← hadj]
  simp

theorem ratio_mem_of_unique [Nonempty n] (K : Subfield ℝ) {A : Matrix n n ℝ}
    (hAK : ∀ i j, A i j ∈ K) {lam : ℝ} (hlam : lam ∈ K)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    (huniq : ∀ w : n → ℝ, A *ᵥ w = lam • w → ∃ t : ℝ, w = t • v)
    (hadj : adjugate (A - lam • (1 : Matrix n n ℝ)) ≠ 0) :
    ∀ i j, v i / v j ∈ K := by
  classical
  set B : Matrix n n ℝ := A - lam • (1 : Matrix n n ℝ) with hB
  have hBK : ∀ i j, B i j ∈ K := by
    intro i j
    simp only [hB, sub_apply, smul_apply, one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simpa using K.sub_mem (hAK i i) (by simpa using hlam)
    · simp only [if_neg h, mul_zero, sub_zero]
      exact hAK i j

  have hBv : B *ᵥ v = 0 := by
    simp only [hB, sub_mulVec, smul_mulVec, one_mulVec, hAv, sub_self]
  have hvne : v ≠ 0 := by
    intro h
    have hpos := hv (Classical.arbitrary n)
    rw [h] at hpos
    simp at hpos
  have hdet : B.det = 0 := by
    by_contra hdet
    exact hvne (Matrix.eq_zero_of_mulVec_eq_zero hdet hBv)
  have hcol : ∀ c : n, B *ᵥ (fun r => adjugate B r c) = 0 := by
    intro c
    have hmul : B * adjugate B = 0 := by
      rw [mul_adjugate, hdet, zero_smul]
    funext i
    have : (B * adjugate B) i c = 0 := by rw [hmul]; simp
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have heigen : ∀ c : n, A *ᵥ (fun r => adjugate B r c) = lam • (fun r => adjugate B r c) := by
    intro c
    have := hcol c
    simp only [hB, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    exact this

  obtain ⟨i0, j0, hij⟩ : ∃ i j, adjugate B i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hadj (by funext i j; exact h i j)
  obtain ⟨t, ht⟩ := huniq _ (heigen j0)
  have htne : t ≠ 0 := by
    intro h
    rw [h] at ht
    have := congrFun ht i0
    simp at this
    exact hij this
  intro i j
  have hi : adjugate B i j0 = t * v i := by
    have := congrFun ht i; simpa using this
  have hj : adjugate B j j0 = t * v j := by
    have := congrFun ht j; simpa using this
  have hvj0 : v j ≠ 0 := ne_of_gt (hv j)
  have hratio : adjugate B i j0 / adjugate B j j0 = v i / v j := by
    rw [hi, hj, div_eq_div_iff (mul_ne_zero htne hvj0) hvj0]
    ring
  rw [← hratio]
  exact K.div_mem (adjugate_mem_of_mem K hBK i j0) (adjugate_mem_of_mem K hBK j j0)

theorem ratio_mem_of_primitive [Nonempty n] (K : Subfield ℝ) {A : Matrix n n ℝ}
    (hAK : ∀ i j, A i j ∈ K) {m : ℕ} (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} (hlam : lam ∈ K)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    (hadj : adjugate (A - lam • (1 : Matrix n n ℝ)) ≠ 0) :
    ∀ i j, v i / v j ∈ K :=
  ratio_mem_of_unique K hAK hlam hv hAv
    (fun _ hw => exists_smul_eq_of_primitive hAm hv hAv hw) hadj

noncomputable def ratSubfield : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem mem_ratSubfield_iff {x : ℝ} : x ∈ ratSubfield ↔ ∃ q : ℚ, (q : ℝ) = x :=
  RingHom.mem_fieldRange

theorem ratio_isRat_of_rat_primitive [Nonempty n] {A : Matrix n n ℝ}
    (hAK : ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j) {m : ℕ} (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} (hlam : ∃ q : ℚ, (q : ℝ) = lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    (hadj : adjugate (A - lam • (1 : Matrix n n ℝ)) ≠ 0) :
    ∀ i j, ∃ q : ℚ, (q : ℝ) = v i / v j := by
  intro i j
  exact mem_ratSubfield_iff.mp
    (ratio_mem_of_primitive ratSubfield (fun i j => mem_ratSubfield_iff.mpr (hAK i j))
      hAm (mem_ratSubfield_iff.mpr hlam) hv hAv hadj i j)

theorem not_rat_primitive_of_irrational_ratio [Nonempty n] {A : Matrix n n ℝ}
    (hAK : ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j) {m : ℕ} (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} (hlam : ∃ q : ℚ, (q : ℝ) = lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    (hadj : adjugate (A - lam • (1 : Matrix n n ℝ)) ≠ 0)
    {i j : n} (hirr : Irrational (v i / v j)) : False := by
  obtain ⟨q, hq⟩ := ratio_isRat_of_rat_primitive hAK hAm hlam hv hAv hadj i j
  exact hirr ⟨q, hq⟩

theorem no_rat_primitive_carries_sqrt_two_ratio [Nonempty n] {A : Matrix n n ℝ}
    (hAK : ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j) {m : ℕ} (hAm : ∀ i j, 0 < (A ^ m) i j)
    {lam : ℝ} (hlam : ∃ q : ℚ, (q : ℝ) = lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = lam • v)
    (hadj : adjugate (A - lam • (1 : Matrix n n ℝ)) ≠ 0)
    {i j : n} (hratio : v i / v j = Real.sqrt 2) : False :=
  not_rat_primitive_of_irrational_ratio hAK hAm hlam hv hAv hadj
    (by rw [hratio]; exact irrational_sqrt_two)

noncomputable def onesTwo : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

theorem onesTwo_pos : ∀ i j, 0 < onesTwo i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [onesTwo]

theorem onesTwo_has_positive_eigenvector :
    onesTwo *ᵥ (fun _ => (1 : ℝ)) = (2 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext i
  fin_cases i <;> simp [onesTwo, mulVec, dotProduct] <;> norm_num

theorem eigendirection_not_unique_without_primitivity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (v w : Fin 2 → ℝ),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < v i) ∧
      A *ᵥ v = lam • v ∧ A *ᵥ w = lam • w ∧ ¬ ∃ t : ℝ, w = t • v := by
  refine ⟨1, 1, (fun _ => 1), (fun i => if i = 0 then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro i; norm_num
  · simp
  · simp
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp at h0 h1
    linarith

theorem rat_eigenvalue_can_have_irrational_ratio :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (v : Fin 2 → ℝ),
      (∀ i j, ∃ q : ℚ, (q : ℝ) = A i j) ∧ (∃ q : ℚ, (q : ℝ) = lam) ∧
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 < v i) ∧
      A *ᵥ v = lam • v ∧ Irrational (v 0 / v 1) := by
  refine ⟨1, 1, (fun i => if i = 0 then Real.sqrt 2 else 1), ?_, ⟨1, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · exact ⟨1, by subst h; simp⟩
    · exact ⟨0, by simp [Matrix.one_apply_ne h]⟩
  · intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro i
    by_cases h : i = 0
    · simp [h, Real.sqrt_pos]
    · simp [h]
  · simp
  · simpa using irrational_sqrt_two

end PerronEigendirection
end Mathematics
end RecognitionPhysics
