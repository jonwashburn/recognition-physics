import Mathlib

namespace RecognitionPhysics
namespace Holography
namespace LatticeCauchyShadowIdentity

open scoped BigOperators
open Classical

abbrev Cell := Fin 3 → ℤ

def sgn (b : Bool) : ℤ := if b then 1 else -1

def step (p : Cell) (i : Fin 3) (b : Bool) : Cell :=
  Function.update p i (p i + sgn b)

noncomputable def boundaryFaces (S : Finset Cell) : Finset (Cell × Fin 3 × Bool) :=
  (S ×ˢ (Finset.univ : Finset (Fin 3 × Bool))).filter (fun e => step e.1 e.2.1 e.2.2 ∉ S)

noncomputable def facesAlong (S : Finset Cell) (i : Fin 3) : Finset (Cell × Bool) :=
  (S ×ˢ (Finset.univ : Finset Bool)).filter (fun e => step e.1 i e.2 ∉ S)

noncomputable def axisShadow (S : Finset Cell) (i : Fin 3) : Finset Cell :=
  S.image (fun p => Function.update p i 0)

def ColumnConvex (S : Finset Cell) : Prop :=
  ∀ (i : Fin 3) (p : Cell) (a b t : ℤ),
    Function.update p i a ∈ S → Function.update p i b ∈ S → a ≤ t → t ≤ b →
      Function.update p i t ∈ S

noncomputable def column (S : Finset Cell) (i : Fin 3) (q : Cell) : Finset ℤ :=
  (S.filter (fun p => Function.update p i 0 = q)).image (fun p => p i)

theorem card_boundaryFaces_eq_sum (S : Finset Cell) :
    (boundaryFaces S).card = ∑ i : Fin 3, (facesAlong S i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Cell × Fin 3 × Bool => e.2.1)
    (t := Finset.univ) (by intro x _; simp)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  apply Finset.card_bij (fun e _ => (e.1, e.2.2))
  · intro e he
    simp only [Finset.mem_filter, boundaryFaces, Finset.mem_product, Finset.mem_univ,
      and_true] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    simp only [facesAlong, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h1, h3 ▸ h2⟩
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter] at he₁ he₂
    obtain ⟨_, h₁⟩ := he₁
    obtain ⟨_, h₂⟩ := he₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (h₁.trans h₂.symm) h.2)
  · intro f hf
    simp only [facesAlong, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at hf
    refine ⟨(f.1, i, f.2), ?_, rfl⟩
    simp only [boundaryFaces, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hf.1, hf.2⟩

section OneAxis

variable (S : Finset Cell) (i : Fin 3)

theorem shadow_coord_zero {q : Cell} (hq : q ∈ axisShadow S i) : q i = 0 := by
  simp only [axisShadow, Finset.mem_image] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp

theorem mem_column_iff {q : Cell} (hq : q i = 0) (t : ℤ) :
    t ∈ column S i q ↔ Function.update q i t ∈ S := by
  constructor
  · intro ht
    simp only [column, Finset.mem_image, Finset.mem_filter] at ht
    obtain ⟨p, ⟨hp, hpq⟩, rfl⟩ := ht
    have : Function.update q i (p i) = p := by
      rw [← hpq, Function.update_idem, Function.update_eq_self]
    rw [this]; exact hp
  · intro h
    simp only [column, Finset.mem_image, Finset.mem_filter]
    refine ⟨Function.update q i t, ⟨h, ?_⟩, by simp⟩
    rw [Function.update_idem]
    exact Function.update_eq_self_iff.mpr hq.symm

def IsInterval (C : Finset ℤ) : Prop :=
  ∀ a b t : ℤ, a ∈ C → b ∈ C → a ≤ t → t ≤ b → t ∈ C

theorem column_convex (hS : ColumnConvex S) {q : Cell} (hq : q i = 0) :
    IsInterval (column S i q) := by
  intro a b t ha hb hat htb
  rw [mem_column_iff S i hq] at ha hb ⊢
  exact hS i q a b t ha hb hat htb

theorem column_nonempty {q : Cell} (hq : q ∈ axisShadow S i) : (column S i q).Nonempty := by
  simp only [axisShadow, Finset.mem_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨p i, ?_⟩
  simp only [column, Finset.mem_image, Finset.mem_filter]
  exact ⟨p, ⟨hp, rfl⟩, rfl⟩

theorem mem_fiber_iff {q : Cell} (hq : q i = 0) (e : Cell × Bool) :
    e ∈ (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) ↔
      ∃ t : ℤ, e.1 = Function.update q i t ∧ t ∈ column S i q ∧ (t + sgn e.2) ∉ column S i q := by
  simp only [facesAlong, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨hS1, hstep⟩, hq'⟩
    refine ⟨e.1 i, ?_, ?_, ?_⟩
    · rw [← hq', Function.update_idem, Function.update_eq_self]
    · rw [mem_column_iff S i hq]
      have : Function.update q i (e.1 i) = e.1 := by
        rw [← hq', Function.update_idem, Function.update_eq_self]
      rw [this]; exact hS1
    · rw [mem_column_iff S i hq]
      have : Function.update q i (e.1 i + sgn e.2) = step e.1 i e.2 := by
        rw [step, ← hq', Function.update_idem]
      rw [this]; exact hstep
  · rintro ⟨t, he1, ht, hts⟩
    rw [mem_column_iff S i hq] at ht hts
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [he1]; exact ht
    · rw [he1, step, Function.update_idem, Function.update_self]; exact hts
    · rw [he1, Function.update_idem, Function.update_eq_self_iff.mpr hq.symm]

theorem entrance_iff {q : Cell} (hI : IsInterval (column S i q)) (hne : (column S i q).Nonempty)
    (t : ℤ) :
    (t ∈ column S i q ∧ (t + sgn false) ∉ column S i q) ↔ t = (column S i q).min' hne := by
  simp only [sgn, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨ht, hprev⟩
    have hmin := Finset.min'_le _ _ ht
    rcases lt_or_eq_of_le hmin with hlt | heq
    · exfalso
      exact hprev (hI _ _ _ (Finset.min'_mem _ hne) ht (by omega) (by omega))
    · exact heq.symm
  · rintro rfl
    refine ⟨Finset.min'_mem _ hne, fun h => ?_⟩
    have := Finset.min'_le _ _ h
    omega

theorem exit_iff {q : Cell} (hI : IsInterval (column S i q)) (hne : (column S i q).Nonempty)
    (t : ℤ) :
    (t ∈ column S i q ∧ (t + sgn true) ∉ column S i q) ↔ t = (column S i q).max' hne := by
  simp only [sgn, ↓reduceIte]
  constructor
  · rintro ⟨ht, hnext⟩
    have hmax := Finset.le_max' _ _ ht
    rcases lt_or_eq_of_le hmax with hlt | heq
    · exfalso
      exact hnext (hI _ _ _ ht (Finset.max'_mem _ hne) (by omega) (by omega))
    · exact heq
  · rintro rfl
    refine ⟨Finset.max'_mem _ hne, fun h => ?_⟩
    have := Finset.le_max' _ _ h
    omega

theorem fiber_card_two_of_interval {q : Cell} (hq : q ∈ axisShadow S i)
    (hI : IsInterval (column S i q)) :
    ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card = 2 := by
  have hq0 := shadow_coord_zero S i hq
  have hne := column_nonempty S i hq
  rw [Finset.card_eq_two]
  refine ⟨(Function.update q i ((column S i q).min' hne), false),
    (Function.update q i ((column S i q).max' hne), true), ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    exact Bool.false_ne_true h.2
  · ext e
    rw [mem_fiber_iff S i hq0, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, he1, ht, hts⟩
      cases hb : e.2 with
      | false =>
        left
        have := (entrance_iff S i hI hne t).mp ⟨ht, hb ▸ hts⟩
        exact Prod.ext (he1.trans (by rw [this])) hb
      | true =>
        right
        have := (exit_iff S i hI hne t).mp ⟨ht, hb ▸ hts⟩
        exact Prod.ext (he1.trans (by rw [this])) hb
    · rintro (rfl | rfl)
      · exact ⟨_, rfl, (entrance_iff S i hI hne _).mpr rfl⟩
      · exact ⟨_, rfl, (exit_iff S i hI hne _).mpr rfl⟩

theorem fiber_card_two (hS : ColumnConvex S) {q : Cell} (hq : q ∈ axisShadow S i) :
    ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card = 2 :=
  fiber_card_two_of_interval S i hq (column_convex S i hS (shadow_coord_zero S i hq))

theorem fiber_card_ge_two {q : Cell} (hq : q ∈ axisShadow S i) :
    2 ≤ ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card := by
  have hq0 := shadow_coord_zero S i hq
  have hne := column_nonempty S i hq
  have h1 : (Function.update q i ((column S i q).min' hne), false) ∈
      (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) := by
    rw [mem_fiber_iff S i hq0]
    refine ⟨_, rfl, Finset.min'_mem _ hne, fun h => ?_⟩
    have := Finset.min'_le _ _ h
    simp [sgn] at this
  have h2 : (Function.update q i ((column S i q).max' hne), true) ∈
      (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) := by
    rw [mem_fiber_iff S i hq0]
    refine ⟨_, rfl, Finset.max'_mem _ hne, fun h => ?_⟩
    have := Finset.le_max' _ _ h
    simp [sgn] at this
  have hne12 : (Function.update q i ((column S i q).min' hne), false) ≠
      (Function.update q i ((column S i q).max' hne), true) := by
    intro h; exact Bool.false_ne_true (congrArg Prod.snd h)
  calc 2 = ({(Function.update q i ((column S i q).min' hne), false),
      (Function.update q i ((column S i q).max' hne), true)} : Finset (Cell × Bool)).card :=
        (Finset.card_pair hne12).symm
    _ ≤ _ := Finset.card_le_card (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h1
        · exact h2)

theorem fiber_card_ge_three_of_not_interval {q : Cell} (hq : q ∈ axisShadow S i)
    (hI : ¬ IsInterval (column S i q)) :
    3 ≤ ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card := by
  have hq0 := shadow_coord_zero S i hq
  have hne := column_nonempty S i hq
  simp only [IsInterval, not_forall] at hI
  obtain ⟨a, b, t, ha, hb, hat, htb, ht⟩ := hI

  set D := (column S i q).filter (fun s => s < t) with hD
  have hat' : a < t := lt_of_le_of_ne hat (fun h => ht (by rw [← h]; exact ha))
  have hDne : D.Nonempty := ⟨a, by simp [hD, ha, hat']⟩
  set t' := D.max' hDne with ht'
  have ht'D : t' ∈ D := Finset.max'_mem _ hDne
  have ht'C : t' ∈ column S i q := (Finset.mem_filter.mp ht'D).1
  have ht'lt : t' < t := (Finset.mem_filter.mp ht'D).2
  have hnext : t' + 1 ∉ column S i q := by
    intro h
    have hlt : t' + 1 < t := by
      rcases lt_or_eq_of_le (show t' + 1 ≤ t by omega) with h' | h'
      · exact h'
      · exact absurd (by rw [← h']; exact h) ht
    have : t' + 1 ∈ D := by simp [hD, h, hlt]
    have := Finset.le_max' _ _ this
    omega
  have hmax : t' < (column S i q).max' hne := by
    have := Finset.le_max' _ _ hb
    omega
  set e1 : Cell × Bool := (Function.update q i ((column S i q).min' hne), false)
  set e2 : Cell × Bool := (Function.update q i ((column S i q).max' hne), true)
  set e3 : Cell × Bool := (Function.update q i t', true)
  have h1 : e1 ∈ (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) := by
    rw [mem_fiber_iff S i hq0]
    simp only [e1]
    refine ⟨_, rfl, Finset.min'_mem _ hne, fun h => ?_⟩
    have := Finset.min'_le _ _ h
    simp [sgn] at this
  have h2 : e2 ∈ (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) := by
    rw [mem_fiber_iff S i hq0]
    simp only [e2]
    refine ⟨_, rfl, Finset.max'_mem _ hne, fun h => ?_⟩
    have := Finset.le_max' _ _ h
    simp [sgn] at this
  have h3 : e3 ∈ (facesAlong S i).filter (fun e => Function.update e.1 i 0 = q) := by
    rw [mem_fiber_iff S i hq0]
    simp only [e3]
    exact ⟨t', rfl, ht'C, by simpa [sgn] using hnext⟩
  have h12 : e1 ≠ e2 := fun h => Bool.false_ne_true (congrArg Prod.snd h)
  have h13 : e1 ≠ e3 := fun h => Bool.false_ne_true (congrArg Prod.snd h)
  have h23 : e2 ≠ e3 := by
    intro h
    have := congrFun (congrArg Prod.fst h) i
    simp only [e2, e3, Function.update_self] at this
    omega
  calc 3 = ({e1, e2, e3} : Finset (Cell × Bool)).card := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    _ ≤ _ := Finset.card_le_card (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3)

theorem facesAlong_mapsTo :
    Set.MapsTo (fun e : Cell × Bool => Function.update e.1 i 0) (facesAlong S i) (axisShadow S i) := by
  intro e he
  simp only [Finset.mem_coe, facesAlong, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true] at he
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he.1)

theorem card_facesAlong_eq_sum :
    (facesAlong S i).card =
      ∑ q ∈ axisShadow S i, ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card :=
  Finset.card_eq_sum_card_fiberwise (facesAlong_mapsTo S i)

theorem card_facesAlong_of_columnConvex (hS : ColumnConvex S) :
    (facesAlong S i).card = 2 * (axisShadow S i).card := by
  rw [card_facesAlong_eq_sum, Finset.sum_congr rfl (fun q hq => fiber_card_two S i hS hq)]
  simp [Finset.sum_const, mul_comm]

theorem two_mul_shadow_le_facesAlong : 2 * (axisShadow S i).card ≤ (facesAlong S i).card := by
  rw [card_facesAlong_eq_sum]
  calc 2 * (axisShadow S i).card = ∑ _q ∈ axisShadow S i, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun q hq => fiber_card_ge_two S i hq)

theorem facesAlong_eq_iff :
    (facesAlong S i).card = 2 * (axisShadow S i).card ↔
      ∀ q ∈ axisShadow S i, IsInterval (column S i q) := by
  constructor
  · intro h q hq
    by_contra hI
    have hlt : ∑ _q ∈ axisShadow S i, 2 <
        ∑ q ∈ axisShadow S i,
          ((facesAlong S i).filter (fun e => Function.update e.1 i 0 = q)).card :=
      Finset.sum_lt_sum (fun q hq => fiber_card_ge_two S i hq)
        ⟨q, hq, by have := fiber_card_ge_three_of_not_interval S i hq hI; omega⟩
    rw [← card_facesAlong_eq_sum] at hlt
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    omega
  · intro h
    rw [card_facesAlong_eq_sum,
      Finset.sum_congr rfl (fun q hq => fiber_card_two_of_interval S i hq (h q hq))]
    simp [Finset.sum_const, mul_comm]

end OneAxis

theorem boundaryFaces_card_of_columnConvex (S : Finset Cell) (hS : ColumnConvex S) :
    (boundaryFaces S).card = 2 * ∑ i : Fin 3, (axisShadow S i).card := by
  rw [card_boundaryFaces_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => card_facesAlong_of_columnConvex S i hS)

theorem two_mul_shadows_le_boundaryFaces (S : Finset Cell) :
    2 * ∑ i : Fin 3, (axisShadow S i).card ≤ (boundaryFaces S).card := by
  rw [card_boundaryFaces_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => two_mul_shadow_le_facesAlong S i)

theorem columnConvex_iff_intervals (S : Finset Cell) :
    ColumnConvex S ↔ ∀ i : Fin 3, ∀ q ∈ axisShadow S i, IsInterval (column S i q) := by
  constructor
  · intro hS i q hq
    exact column_convex S i hS (shadow_coord_zero S i hq)
  · intro h i p a b t ha hb hat htb
    have hq : Function.update p i 0 ∈ axisShadow S i := by
      simp only [axisShadow, Finset.mem_image]
      exact ⟨Function.update p i a, ha, by rw [Function.update_idem]⟩
    have hq0 : Function.update p i 0 i = 0 := by simp
    have hI := h i _ hq
    have ha' : a ∈ column S i (Function.update p i 0) := by
      rw [mem_column_iff S i hq0, Function.update_idem]; exact ha
    have hb' : b ∈ column S i (Function.update p i 0) := by
      rw [mem_column_iff S i hq0, Function.update_idem]; exact hb
    have := hI a b t ha' hb' hat htb
    rw [mem_column_iff S i hq0, Function.update_idem] at this
    exact this

theorem boundaryFaces_card_eq_iff_columnConvex (S : Finset Cell) :
    (boundaryFaces S).card = 2 * ∑ i : Fin 3, (axisShadow S i).card ↔ ColumnConvex S := by
  constructor
  · intro h
    rw [columnConvex_iff_intervals]
    intro i
    rw [← facesAlong_eq_iff]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        2 * (axisShadow S i).card ≤ (facesAlong S i).card :=
      fun i _ => two_mul_shadow_le_facesAlong S i
    have hsum : ∑ i : Fin 3, 2 * (axisShadow S i).card = ∑ i : Fin 3, (facesAlong S i).card := by
      rw [← Finset.mul_sum, ← card_boundaryFaces_eq_sum, h]
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)).symm
  · exact boundaryFaces_card_of_columnConvex S

theorem empty_body_identity : (boundaryFaces ∅).card = 2 * ∑ i : Fin 3, (axisShadow ∅ i).card := by
  simp [boundaryFaces, axisShadow]

def gappedPair : Finset Cell := {![0, 0, 0], ![2, 0, 0]}

theorem gappedPair_not_columnConvex : ¬ ColumnConvex gappedPair := by
  intro h
  have h1 := h 0 ![0, 0, 0] 0 2 1 (by decide) (by decide) (by norm_num) (by norm_num)
  exact absurd h1 (by decide)

theorem gappedPair_breaks_identity :
    (boundaryFaces gappedPair).card = 12 ∧ 2 * ∑ i : Fin 3, (axisShadow gappedPair i).card = 10 := by
  constructor <;> decide

theorem latticeCauchyShadowIdentity_cert :
    (∀ S : Finset Cell, ColumnConvex S →
      (boundaryFaces S).card = 2 * ∑ i : Fin 3, (axisShadow S i).card) ∧
    (∀ S : Finset Cell,
      (boundaryFaces S).card = 2 * ∑ i : Fin 3, (axisShadow S i).card ↔ ColumnConvex S) ∧
    (∀ S : Finset Cell, 2 * ∑ i : Fin 3, (axisShadow S i).card ≤ (boundaryFaces S).card) ∧
    (¬ ColumnConvex gappedPair) ∧
    (boundaryFaces gappedPair).card ≠ 2 * ∑ i : Fin 3, (axisShadow gappedPair i).card :=
  ⟨boundaryFaces_card_of_columnConvex, boundaryFaces_card_eq_iff_columnConvex,
    two_mul_shadows_le_boundaryFaces, gappedPair_not_columnConvex, by
    rw [gappedPair_breaks_identity.1, gappedPair_breaks_identity.2]; norm_num⟩

end LatticeCauchyShadowIdentity
end Holography
end RecognitionPhysics
