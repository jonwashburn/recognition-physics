import RecognitionPhysics.Derivation.Holography.CellCoordinates

namespace RecognitionPhysics.Derivation.Holography.ChainRecords

open CellCoordinates

abbrev Sides := Bool × Bool × Bool × Bool

abbrev Boundary (n : ℕ) := Bool × Bool × (Fin n → Sides)

def mark (a b : Bool) := !(a ^^ b)

def otherColumn (t : Layer) := t.2.1 ^^ t.2.2.2

def otherRow (t : Layer) := t.2.2.1 ^^ t.2.2.2

def sides (l r : Layer) : Sides :=
  (mark (column l) (column r), mark (otherColumn l) (otherColumn r),
   mark (row l) (row r), mark (otherRow l) (otherRow r))

def assemble (d u w : Bool) : Sides := (u, u ^^ d, w, w ^^ d)

theorem opposite_mark : ∀ a b c d : Bool,
    mark b d = (mark a c ^^ (mark a b ^^ mark c d)) := by
  decide

theorem layer_marks : ∀ t : Layer,
    mark (column t) (otherColumn t) = closed t ∧
    mark (row t) (otherRow t) = closed t := by
  decide

theorem sides_eq (l r : Layer) :
    sides l r = assemble (closed l ^^ closed r)
      (mark (column l) (column r)) (mark (row l) (row r)) := by
  unfold sides assemble
  rw [opposite_mark (column l) (otherColumn l) (column r) (otherColumn r),
    opposite_mark (row l) (otherRow l) (row r) (otherRow r),
    (layer_marks l).1, (layer_marks l).2, (layer_marks r).1, (layer_marks r).2]

variable {n : ℕ}

def external (c : Chain n) : Boundary n :=
  (closed (c 0), closed (c (Fin.last n)), fun i => sides (c i.castSucc) (c i.succ))

def pack (v : Visible n) : Boundary n :=
  (v.1 0, v.1 (Fin.last n), fun i => assemble (differences v.1 i) (v.2.1 i) (v.2.2 i))

def delta (b : Boundary n) (i : Fin n) := (b.2.2 i).1 ^^ (b.2.2 i).2.1

def read (b : Boundary n) : Visible n :=
  (walk b.1 (delta b), fun i => (b.2.2 i).1, fun i => (b.2.2 i).2.2.1)

def Valid (b : Boundary n) : Prop :=
  (∀ i, delta b i = ((b.2.2 i).2.2.1 ^^ (b.2.2 i).2.2.2)) ∧
  walk b.1 (delta b) (Fin.last n) = b.2.1

theorem external_eq (c : Chain n) : external c = pack (encode c).1 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  exact sides_eq (c i.castSucc) (c i.succ)

theorem delta_pack (v : Visible n) : delta (pack v) = differences v.1 := by
  funext i
  simp only [delta, pack, assemble, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem read_pack (v : Visible n) : read (pack v) = v := by
  unfold read
  rw [delta_pack]
  change (walk (v.1 0) (differences v.1), v.2.1, v.2.2) = v
  rw [walk_differences]

theorem pack_valid (v : Visible n) : Valid (pack v) := by
  unfold Valid
  rw [delta_pack]
  constructor
  · intro i
    simp only [pack, assemble, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · exact congrFun (walk_differences v.1) (Fin.last n)

theorem recover_sides : ∀ t : Sides,
    (t.1 ^^ t.2.1) = (t.2.2.1 ^^ t.2.2.2) →
    assemble (t.1 ^^ t.2.1) t.1 t.2.2.1 = t := by
  decide

theorem pack_read {b : Boundary n} (hb : Valid b) : pack (read b) = b := by
  refine Prod.ext (walk_zero b.1 (delta b)) (Prod.ext hb.2 ?_)
  funext i
  change assemble (differences (walk b.1 (delta b)) i) (b.2.2 i).1 (b.2.2 i).2.2.1 = _
  rw [differences_walk]
  exact recover_sides (b.2.2 i) (hb.1 i)

theorem read_external (c : Chain n) : read (external c) = (encode c).1 := by
  rw [external_eq, read_pack]

theorem every_layer_readable (c : Chain n) (i : Fin (n + 1)) :
    walk (external c).1 (delta (external c)) i = closed (c i) :=
  congrArg (fun v : Visible n => v.1 i) (read_external c)

theorem external_decode (v : Visible n) (h : Hidden n) :
    external (decode (v, h)) = pack v := by
  rw [external_eq, encode_decode]

def zeroHidden (n : ℕ) : Hidden n := (false, false, fun _ => false)

theorem image_iff (b : Boundary n) : b ∈ Set.range (external (n := n)) ↔ Valid b := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [external_eq]
    exact pack_valid _
  · intro hb
    exact ⟨decode (read b, zeroHidden n), (external_decode _ _).trans (pack_read hb)⟩

def imageEquiv (n : ℕ) : Visible n ≃ Set.range (external (n := n)) where
  toFun v := ⟨pack v, (image_iff _).mpr (pack_valid v)⟩
  invFun b := read b.1
  left_inv := read_pack
  right_inv b := Subtype.ext (pack_read ((image_iff b.1).mp b.2))

def fiberEquiv (b : Boundary n) (hb : Valid b) :
    {c : Chain n // external c = b} ≃ Hidden n where
  toFun c := (encode c.1).2
  invFun h := ⟨decode (read b, h), (external_decode _ _).trans (pack_read hb)⟩
  left_inv c := by
    apply Subtype.ext
    change decode (read b, (encode c.1).2) = c.1
    have he : read b = (encode c.1).1 := (congrArg read c.2.symm).trans (read_external _)
    rw [he]
    exact decode_encode _
  right_inv h := congrArg Prod.snd (encode_decode (read b, h))

theorem image_card (n : ℕ) : Nat.card (Set.range (external (n := n))) = 2 ^ (3 * n + 1) :=
  (Nat.card_congr (imageEquiv n).symm).trans (visible_card n)

theorem fiber_card (b : Boundary n) (hb : Valid b) :
    Nat.card {c : Chain n // external c = b} = 2 ^ (n + 3) :=
  (Nat.card_congr (fiberEquiv b hb)).trans (hidden_card n)

theorem impossible (b : Boundary n) (hb : ¬ Valid b) :
    IsEmpty {c : Chain n // external c = b} :=
  ⟨fun c => hb ((image_iff b).mp ⟨c.1, c.2⟩)⟩

end RecognitionPhysics.Derivation.Holography.ChainRecords
