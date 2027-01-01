import RecognitionPhysics.Derivation.Holography.PairCoordinates

namespace RecognitionPhysics.Derivation.Holography.PairRecords

open RecognitionPhysics.Holography.CellGluedPair
open CellCoordinates ChainRecords PairCoordinates

def Admissible (xs : List Bool) : Prop :=
  ∃ a b u v w z r s t q : Bool, xs = [a, b, u, v, w, z, r, s, t, q] ∧
    (u ^^ v) = (w ^^ z) ∧ (r ^^ s) = (t ^^ q) ∧ (a ^^ u ^^ v) = (b ^^ r ^^ s)

theorem xor_cross : ∀ a b d : Bool, (a ^^ d) = b ↔ a = (b ^^ d) := by
  decide

theorem walk_two (a : Bool) (d : Fin 2 → Bool) :
    walk a d (Fin.last 2) = (a ^^ d 0 ^^ d 1) := by
  change walk a d (1 : Fin 2).succ = _
  rw [walk_succ]
  change (walk a d (0 : Fin 2).succ ^^ d 1) = _
  rw [walk_succ]
  change (walk a d 0 ^^ d 0 ^^ d 1) = _
  rw [walk_zero]

theorem valid_pair (b : Boundary 2) :
    Valid b ↔
      ((b.2.2 0).1 ^^ (b.2.2 0).2.1) = ((b.2.2 0).2.2.1 ^^ (b.2.2 0).2.2.2) ∧
      ((b.2.2 1).1 ^^ (b.2.2 1).2.1) = ((b.2.2 1).2.2.1 ^^ (b.2.2 1).2.2.2) ∧
      (b.1 ^^ (b.2.2 0).1 ^^ (b.2.2 0).2.1) = (b.2.1 ^^ (b.2.2 1).1 ^^ (b.2.2 1).2.1) := by
  rw [Valid, walk_two, Fin.forall_fin_two, and_assoc, xor_cross (b.1 ^^ delta b 0)]
  simp only [delta, Bool.xor_assoc]

theorem list_mem (b : Boundary 2) :
    asList b ∈ Set.range faceRecord ↔ b ∈ Set.range (external (n := 2)) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨layers c, asList_injective ((asList_external c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨layers.symm c, ?_⟩
    rw [← asList_external, layers.apply_symm_apply]

theorem unlist_mem {xs : List Bool} (hx : xs ∈ Set.range faceRecord) :
    unlist xs ∈ Set.range (external (n := 2)) ∧ asList (unlist xs) = xs := by
  obtain ⟨c, rfl⟩ := hx
  rw [← asList_external, unlist_asList]
  exact ⟨⟨layers c, rfl⟩, rfl⟩

theorem image_exact (xs : List Bool) : xs ∈ Set.range faceRecord ↔ Admissible xs := by
  constructor
  · intro hx
    obtain ⟨h, e⟩ := unlist_mem hx
    let b := unlist xs
    exact ⟨b.1, b.2.1, (b.2.2 0).1, (b.2.2 0).2.1, (b.2.2 0).2.2.1, (b.2.2 0).2.2.2,
           (b.2.2 1).1, (b.2.2 1).2.1, (b.2.2 1).2.2.1, (b.2.2 1).2.2.2,
           e.symm, (valid_pair b).mp ((image_iff b).mp h)⟩
  · rintro ⟨a, b, u, v, w, z, r, s, t, q, rfl, h⟩
    let k := ten a b u v w z r s t q
    exact (list_mem k).mpr ((image_iff k).mpr ((valid_pair k).mpr h))

def listEquiv : Set.range (external (n := 2)) ≃ Set.range faceRecord where
  toFun b := ⟨asList b.1, (list_mem _).mpr b.2⟩
  invFun xs := ⟨unlist xs.1, (unlist_mem xs.2).1⟩
  left_inv b := Subtype.ext (unlist_asList b.1)
  right_inv xs := Subtype.ext (unlist_mem xs.2).2

def recordBits : Visible 2 ≃ Set.range faceRecord := (imageEquiv 2).trans listEquiv

def freeBits (xs : List Bool) (h : Admissible xs) :
    {c : CellPairCfg // faceRecord c = xs} ≃ Hidden 2 := by
  obtain ⟨hmem, he⟩ := unlist_mem ((image_exact xs).mpr h)
  refine (Equiv.subtypeEquiv layers ?_).trans (fiberEquiv (unlist xs) ((image_iff _).mp hmem))
  intro c
  change faceRecord c = xs ↔ external (layers c) = unlist xs
  rw [← asList_external, ← asList_injective.eq_iff, he]

theorem record_count : Nat.card (Set.range faceRecord) = 128 := by
  rw [Nat.card_congr recordBits.symm, visible_card]
  rfl

theorem fiber_count (xs : List Bool) (h : Admissible xs) :
    Nat.card {c : CellPairCfg // faceRecord c = xs} = 32 := by
  rw [Nat.card_congr (freeBits xs h), hidden_card]
  rfl

theorem empty_fiber (xs : List Bool) (h : ¬ Admissible xs) :
    IsEmpty {c : CellPairCfg // faceRecord c = xs} :=
  ⟨fun c => h ((image_exact xs).mp ⟨c.1, c.2⟩)⟩

end RecognitionPhysics.Derivation.Holography.PairRecords
