import Mathlib

set_option maxRecDepth 4096

namespace RecognitionPhysics
namespace Holography
namespace HorizonOneSidedCut

abbrev CutCfg (a s b r : ℕ) :=
  (Fin a → ZMod 2) × (Fin s → ZMod 2) × (Fin b → ZMod 2) × (Fin (r + 1) → ZMod 2)

def cutSum {a s b r : ℕ} (c : CutCfg a s b r) : ZMod 2 :=
  (∑ i, c.1 i) + (∑ j, c.2.1 j) + (∑ l, c.2.2.1 l) + (∑ p, c.2.2.2 p)

def cutClosed {a s b r : ℕ} (c : CutCfg a s b r) : Prop := cutSum c = 0

instance {a s b r : ℕ} : DecidablePred (cutClosed (a := a) (s := s) (b := b) (r := r)) :=
  fun c => by unfold cutClosed; infer_instance

def closedSet (a s b r : ℕ) : Finset (CutCfg a s b r) :=
  Finset.univ.filter cutClosed

def spike (r : ℕ) (x : ZMod 2) : Fin (r + 1) → ZMod 2 := fun p => if p = 0 then x else 0

theorem sum_spike (r : ℕ) (x : ZMod 2) : ∑ p, spike r x p = x := by
  simp only [spike]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (r + 1)) (fun _ => x)]
  simp

def compA {a s b r : ℕ} (gA : Fin a → ZMod 2) (gS : Fin s → ZMod 2) : CutCfg a s b r :=
  (gA, gS, (0 : Fin b → ZMod 2), spike r (-((∑ i, gA i) + (∑ j, gS j))))

def compB {a s b r : ℕ} (gS : Fin s → ZMod 2) (gB : Fin b → ZMod 2) : CutCfg a s b r :=
  ((0 : Fin a → ZMod 2), gS, gB, spike r (-((∑ j, gS j) + (∑ l, gB l))))

def compAB {a s b r : ℕ} (gA : Fin a → ZMod 2) (gS : Fin s → ZMod 2) (gB : Fin b → ZMod 2) :
    CutCfg a s b r :=
  (gA, gS, gB, spike r (-((∑ i, gA i) + (∑ j, gS j) + (∑ l, gB l))))

theorem compA_closed {a s b r : ℕ} (gA : Fin a → ZMod 2) (gS : Fin s → ZMod 2) :
    cutClosed (compA (b := b) (r := r) gA gS) := by
  show cutSum (compA (b := b) (r := r) gA gS) = 0
  simp only [compA, cutSum, Pi.zero_apply, Finset.sum_const_zero, sum_spike]
  ring

theorem compB_closed {a s b r : ℕ} (gS : Fin s → ZMod 2) (gB : Fin b → ZMod 2) :
    cutClosed (compB (a := a) (r := r) gS gB) := by
  show cutSum (compB (a := a) (r := r) gS gB) = 0
  simp only [compB, cutSum, Pi.zero_apply, Finset.sum_const_zero, sum_spike]
  ring

theorem compAB_closed {a s b r : ℕ} (gA : Fin a → ZMod 2) (gS : Fin s → ZMod 2)
    (gB : Fin b → ZMod 2) : cutClosed (compAB (r := r) gA gS gB) := by
  show cutSum (compAB (r := r) gA gS gB) = 0
  simp only [compAB, cutSum, sum_spike]
  ring

def projA {a s b r : ℕ} (c : CutCfg a s b r) : (Fin a → ZMod 2) × (Fin s → ZMod 2) :=
  (c.1, c.2.1)

def projB {a s b r : ℕ} (c : CutCfg a s b r) : (Fin s → ZMod 2) × (Fin b → ZMod 2) :=
  (c.2.1, c.2.2.1)

def projAB {a s b r : ℕ} (c : CutCfg a s b r) :
    (Fin a → ZMod 2) × (Fin s → ZMod 2) × (Fin b → ZMod 2) :=
  (c.1, c.2.1, c.2.2.1)

def projSeam {a s b r : ℕ} (c : CutCfg a s b r) : Fin s → ZMod 2 := c.2.1

theorem card_fun_zmod (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp

theorem margA_image_univ (a s b r : ℕ) :
    (closedSet a s b r).image projA = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨gA, gS⟩
  refine Finset.mem_image.mpr ⟨compA gA gS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact compA_closed gA gS
  · rfl

theorem margB_image_univ (a s b r : ℕ) :
    (closedSet a s b r).image projB = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨gS, gB⟩
  refine Finset.mem_image.mpr ⟨compB gS gB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact compB_closed gS gB
  · rfl

theorem margAB_image_univ (a s b r : ℕ) :
    (closedSet a s b r).image projAB = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨gA, gS, gB⟩
  refine Finset.mem_image.mpr ⟨compAB gA gS gB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact compAB_closed gA gS gB
  · rfl

theorem margA_card (a s b r : ℕ) :
    ((closedSet a s b r).image projA).card = 2 ^ (a + s) := by
  rw [margA_image_univ, Finset.card_univ, Fintype.card_prod, card_fun_zmod, card_fun_zmod,
    pow_add]

theorem margB_card (a s b r : ℕ) :
    ((closedSet a s b r).image projB).card = 2 ^ (s + b) := by
  rw [margB_image_univ, Finset.card_univ, Fintype.card_prod, card_fun_zmod, card_fun_zmod,
    pow_add]

theorem margAB_card (a s b r : ℕ) :
    ((closedSet a s b r).image projAB).card = 2 ^ (a + s + b) := by
  rw [margAB_image_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    card_fun_zmod, card_fun_zmod, card_fun_zmod, ← pow_add, ← pow_add, add_assoc]

theorem margA_bits (a s b r : ℕ) :
    Nat.log2 (((closedSet a s b r).image projA).card) = a + s := by
  rw [margA_card, Nat.log2_eq_log_two]; exact Nat.log_pow one_lt_two _

theorem margB_bits (a s b r : ℕ) :
    Nat.log2 (((closedSet a s b r).image projB).card) = s + b := by
  rw [margB_card, Nat.log2_eq_log_two]; exact Nat.log_pow one_lt_two _

theorem margAB_bits (a s b r : ℕ) :
    Nat.log2 (((closedSet a s b r).image projAB).card) = a + s + b := by
  rw [margAB_card, Nat.log2_eq_log_two]; exact Nat.log_pow one_lt_two _

theorem seam_posted_by_A (a s b r : ℕ) :
    (closedSet a s b r).image projSeam = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro gS
  refine Finset.mem_image.mpr ⟨compA (a := a) (b := b) (r := r) 0 gS,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact compA_closed 0 gS
  · rfl

theorem seam_posted_by_B (a s b r : ℕ) :
    (closedSet a s b r).image projSeam = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro gS
  refine Finset.mem_image.mpr ⟨compB (a := a) (b := b) (r := r) gS 0,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · exact compB_closed gS 0
  · rfl

theorem seam_card (a s b r : ℕ) :
    ((closedSet a s b r).image projSeam).card = 2 ^ s := by
  rw [seam_posted_by_A, Finset.card_univ, card_fun_zmod]

theorem seam_identity (a s b r : ℕ) :
    Nat.log2 (((closedSet a s b r).image projA).card)
        + Nat.log2 (((closedSet a s b r).image projB).card)
      = Nat.log2 (((closedSet a s b r).image projAB).card) + s := by
  rw [margA_bits, margB_bits, margAB_bits]; omega

def HorizonSumsPerSide (a s b r : ℕ) (horizonRecord : ℕ) : Prop :=
  horizonRecord
    = Nat.log2 (((closedSet a s b r).image projA).card)
      + Nat.log2 (((closedSet a s b r).image projB).card)

theorem horizon_record_double_posts_seam (a s b r horizonRecord : ℕ)
    (h : HorizonSumsPerSide a s b r horizonRecord) :
    horizonRecord = Nat.log2 (((closedSet a s b r).image projAB).card) + s := by
  rw [h]; exact seam_identity a s b r

theorem severed_edge_seam_is_two (r : ℕ) :
    Nat.log2 (((closedSet 2 2 2 r).image projA).card)
        + Nat.log2 (((closedSet 2 2 2 r).image projB).card)
      = Nat.log2 (((closedSet 2 2 2 r).image projAB).card) + 2 :=
  seam_identity 2 2 2 r

theorem kappa_per_pixel_is_four (r : ℕ) :
    Nat.log2 (((closedSet 2 2 2 r).image projA).card) = 4 := by
  rw [margA_bits]

theorem domino_face_capacity (r : ℕ) :
    ((closedSet 2 2 2 r).image projA).card = 16 := by
  rw [margA_card]; norm_num

def horizon_carries_one_side : Prop :=
  (∀ a s b r : ℕ, (closedSet a s b r).image projSeam = Finset.univ)
  ∧ (∀ a s b r : ℕ, ((closedSet a s b r).image projSeam).card = 2 ^ s)
  ∧ (∀ a s b r : ℕ,
      Nat.log2 (((closedSet a s b r).image projA).card)
          + Nat.log2 (((closedSet a s b r).image projB).card)
        = Nat.log2 (((closedSet a s b r).image projAB).card) + s)
  ∧ (∀ a s b r horizonRecord : ℕ, HorizonSumsPerSide a s b r horizonRecord →
      horizonRecord = Nat.log2 (((closedSet a s b r).image projAB).card) + s)
  ∧ (∀ r : ℕ, Nat.log2 (((closedSet 2 2 2 r).image projA).card) = 4)

theorem horizon_carries_one_side_holds : horizon_carries_one_side :=
  ⟨seam_posted_by_A, seam_card, seam_identity, horizon_record_double_posts_seam,
    kappa_per_pixel_is_four⟩

theorem horizonOneSidedCutCert : horizon_carries_one_side :=
  horizon_carries_one_side_holds

end HorizonOneSidedCut
end Holography
end RecognitionPhysics
