import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Physics.HandCount

open scoped BigOperators

abbrev Mode := Fin 5

abbrev Record := Finset Mode

def evenRecords : Finset Record := Finset.univ.filter (fun S => S.card % 2 = 0)

def ind (i : Mode) (S : Record) : ℚ := if i ∈ S then 1 else 0

def chg (p : Mode → ℚ) (S : Record) : ℚ := ∑ i, p i * ind i S

def tot (p : Mode → ℚ) : ℚ := ∑ i, p i

def dot (p q : Mode → ℚ) : ℚ := ∑ i, p i * q i

theorem chg_eq_sum_mem (p : Mode → ℚ) (S : Record) : chg p S = ∑ i ∈ S, p i := by
  simp [chg, ind, Finset.sum_ite_mem]

theorem evenRecords_card : evenRecords.card = 16 := by decide

def indN (i : Mode) (S : Record) : ℕ := if i ∈ S then 1 else 0

def indRow (S : Record) : ℕ × ℕ × ℕ × ℕ × ℕ := (indN 0 S, indN 1 S, indN 2 S, indN 3 S, indN 4 S)

def rowList : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0), (0,1,1,0,0), (1,0,0,1,0), (0,1,0,1,0), (0,0,1,1,0), (1,1,1,1,0),
   (1,0,0,0,1), (0,1,0,0,1), (0,0,1,0,1), (1,1,1,0,1), (0,0,0,1,1), (1,1,0,1,1), (1,0,1,1,1), (0,1,1,1,1)]

theorem indRow_list : (evenRecords.val.map indRow : Multiset _) = (rowList : Multiset _) := by
  decide

theorem sum_even (G : ℕ × ℕ × ℕ × ℕ × ℕ → ℚ) :
    ∑ S ∈ evenRecords, G (indRow S) = (rowList.map G).sum := by
  rw [Finset.sum_eq_multiset_sum, show (fun S => G (indRow S)) = G ∘ indRow from rfl, ← Multiset.map_map G indRow,
    indRow_list, Multiset.map_coe, Multiset.sum_coe]

def rowChg (p : Mode → ℚ) (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℚ :=
  p 0 * (x.1 : ℚ) + p 1 * (x.2.1 : ℚ) + p 2 * (x.2.2.1 : ℚ) + p 3 * (x.2.2.2.1 : ℚ) + p 4 * (x.2.2.2.2 : ℚ)

theorem ind_eq (i : Mode) (S : Record) : ind i S = (indN i S : ℚ) := by
  unfold ind indN; split_ifs <;> simp

theorem chg_row (p : Mode → ℚ) (S : Record) : chg p S = rowChg p (indRow S) := by
  simp only [chg, rowChg, indRow, ind_eq, Fin.sum_univ_five]

theorem linear_sum (p : Mode → ℚ) : ∑ S ∈ evenRecords, chg p S = 8 * tot p := by
  simp_rw [chg_row]
  rw [sum_even (rowChg p)]
  simp [rowList, rowChg, tot, Fin.sum_univ_five]
  ring

theorem triangle_sum (p q r : Mode → ℚ) :
    ∑ S ∈ evenRecords, chg p S * chg q S * chg r S =
      2 * tot p * tot q * tot r + 2 * (tot p * dot q r + tot q * dot p r + tot r * dot p q) := by
  simp_rw [chg_row]
  rw [sum_even (fun x => rowChg p x * rowChg q x * rowChg r x)]
  simp [rowList, rowChg, tot, dot, Fin.sum_univ_five]
  ring

theorem triangles_vanish (p q r : Mode → ℚ) (hp : tot p = 0) (hq : tot q = 0) (hr : tot r = 0) :
    ∑ S ∈ evenRecords, chg p S * chg q S * chg r S = 0 := by
  rw [triangle_sum, hp, hq, hr]; ring

theorem cube_sum (p : Mode → ℚ) :
    ∑ S ∈ evenRecords, chg p S ^ 3 = 2 * tot p * (tot p ^ 2 + 3 * dot p p) := by
  have h := triangle_sum p p p
  simp only [show ∀ x : ℚ, x * x * x = x ^ 3 from fun x => by ring] at h
  rw [h]; ring

theorem dot_self_nonneg (p : Mode → ℚ) : 0 ≤ dot p p := by
  unfold dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

theorem count_kept_iff_zero_total (p : Mode → ℚ) :
    (∑ S ∈ evenRecords, chg p S = 0 ∧ ∑ S ∈ evenRecords, chg p S ^ 3 = 0) ↔ tot p = 0 := by
  rw [linear_sum, cube_sum]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; rw [h]; norm_num

theorem cube_breaks_of_total (p : Mode → ℚ) (hp : tot p ≠ 0) : ∑ S ∈ evenRecords, chg p S ^ 3 ≠ 0 := by
  rw [cube_sum]
  have h2 : 0 < tot p ^ 2 := by positivity
  have h3 := dot_self_nonneg p
  have : 0 < tot p ^ 2 + 3 * dot p p := by linarith
  exact mul_ne_zero (mul_ne_zero two_ne_zero hp) this.ne'

def y6 : Mode → ℚ := ![-2, -2, -2, 3, 3]

def t3 : Mode → ℚ := ![1, -1, 0, 0, 0]

def c8 : Mode → ℚ := ![1, 1, -2, 0, 0]

def t2 : Mode → ℚ := ![0, 0, 0, 1, -1]

def cost : Mode → ℚ := ![4, 4, 4, 6, 6]

theorem y6_from_cost (i : Mode) : 2 * y6 i = 5 * cost i - 24 := by fin_cases i <;> simp [y6, cost] <;> norm_num

theorem tot_y6 : tot y6 = 0 := by simp [tot, y6, Fin.sum_univ_five]; norm_num
theorem tot_t3 : tot t3 = 0 := by simp [tot, t3, Fin.sum_univ_five]
theorem tot_c8 : tot c8 = 0 := by simp [tot, c8, Fin.sum_univ_five]; norm_num
theorem tot_t2 : tot t2 = 0 := by simp [tot, t2, Fin.sum_univ_five]

theorem record_counts :
    ∑ S ∈ evenRecords, chg y6 S = 0 ∧
    ∑ S ∈ evenRecords, chg y6 S * chg y6 S * chg y6 S = 0 ∧
    ∑ S ∈ evenRecords, chg t3 S * chg t3 S * chg y6 S = 0 ∧
    ∑ S ∈ evenRecords, chg t2 S * chg t2 S * chg y6 S = 0 ∧
    ∑ S ∈ evenRecords, chg c8 S * chg c8 S * chg c8 S = 0 ∧
    ∑ S ∈ evenRecords, chg y6 S * chg y6 S * chg c8 S = 0 ∧
    ∑ S ∈ evenRecords, chg y6 S * chg y6 S * chg t2 S = 0 := by
  refine ⟨by rw [linear_sum, tot_y6]; ring, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact triangles_vanish _ _ _ (by first | exact tot_y6 | exact tot_t3 | exact tot_t2 | exact tot_c8)
      (by first | exact tot_y6 | exact tot_t3 | exact tot_t2 | exact tot_c8)
      (by first | exact tot_y6 | exact tot_t3 | exact tot_t2 | exact tot_c8)

theorem cost_breaks : ∑ S ∈ evenRecords, chg cost S = 192 ∧ ∑ S ∈ evenRecords, chg cost S ^ 3 ≠ 0 := by
  refine ⟨by rw [linear_sum]; simp [tot, cost, Fin.sum_univ_five]; norm_num, cube_breaks_of_total _ ?_⟩
  simp [tot, cost, Fin.sum_univ_five]; norm_num

end RecognitionPhysics.Physics.HandCount
