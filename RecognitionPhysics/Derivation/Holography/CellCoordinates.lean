import Mathlib

namespace RecognitionPhysics.Derivation.Holography.CellCoordinates

abbrev Layer := Bool × Bool × Bool × Bool

abbrev Chain (n : ℕ) := Fin (n + 1) → Layer

abbrev Visible (n : ℕ) := (Fin (n + 1) → Bool) × (Fin n → Bool) × (Fin n → Bool)

abbrev Hidden (n : ℕ) := Bool × Bool × (Fin (n + 1) → Bool)

def closed (t : Layer) := !(t.1 ^^ t.2.1 ^^ t.2.2.1 ^^ t.2.2.2)

def column (t : Layer) := t.1 ^^ t.2.2.1

def row (t : Layer) := t.1 ^^ t.2.1

def make (p x y a : Bool) : Layer :=
  (a, a ^^ y, a ^^ x, !p ^^ a ^^ x ^^ y)

theorem make_layer : ∀ t : Layer, make (closed t) (column t) (row t) t.1 = t := by
  decide

theorem read_layer : ∀ p x y a : Bool,
    closed (make p x y a) = p ∧ column (make p x y a) = x ∧ row (make p x y a) = y := by
  decide

variable {n : ℕ}

def walk (start : Bool) (delta : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  Fin.induction (motive := fun _ => Bool) start (fun k b => b ^^ delta k) i

theorem walk_zero (start : Bool) (delta : Fin n → Bool) : walk start delta 0 = start := by
  simp [walk]

theorem walk_succ (start : Bool) (delta : Fin n → Bool) (k : Fin n) :
    walk start delta k.succ = (walk start delta k.castSucc ^^ delta k) := by
  simp [walk]

def differences (f : Fin (n + 1) → Bool) (k : Fin n) := f k.castSucc ^^ f k.succ

theorem walk_differences (f : Fin (n + 1) → Bool) : walk (f 0) (differences f) = f := by
  funext i
  induction i using Fin.induction with
  | zero => exact walk_zero _ _
  | succ k ih =>
    rw [walk_succ, ih, differences, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem differences_walk (a : Bool) (d : Fin n → Bool) : differences (walk a d) = d := by
  funext k
  rw [differences, walk_succ, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

def strip (f : Fin (n + 1) → Bool) (k : Fin n) := !(differences f k)

def restore (a : Bool) (s : Fin n → Bool) := walk a (fun k => !(s k))

theorem restore_strip (f : Fin (n + 1) → Bool) : restore (f 0) (strip f) = f := by
  simp only [restore, strip, Bool.not_not, walk_differences]

theorem strip_restore (a : Bool) (s : Fin n → Bool) : strip (restore a s) = s := by
  funext k
  rw [strip, restore, differences_walk, Bool.not_not]

def encode (c : Chain n) : Visible n × Hidden n :=
  ((closed ∘ c, strip (column ∘ c), strip (row ∘ c)),
   (column (c 0), row (c 0), fun i => (c i).1))

def decode (d : Visible n × Hidden n) : Chain n :=
  fun i => make (d.1.1 i) (restore d.2.1 d.1.2.1 i) (restore d.2.2.1 d.1.2.2 i) (d.2.2.2 i)

theorem decode_encode (c : Chain n) : decode (encode c) = c := by
  funext i
  change make (closed (c i))
    (restore ((column ∘ c) 0) (strip (column ∘ c)) i)
    (restore ((row ∘ c) 0) (strip (row ∘ c)) i) (c i).1 = c i
  rw [restore_strip, restore_strip]
  exact make_layer _

theorem encode_decode (d : Visible n × Hidden n) : encode (decode d) = d := by
  rcases d with ⟨⟨p, u, w⟩, x, y, a⟩
  let c := decode ((p, u, w), x, y, a)
  have hp : closed ∘ c = p := funext fun i => (read_layer (p i) _ _ _).1
  have hx : column ∘ c = restore x u := funext fun i => (read_layer _ _ _ _).2.1
  have hy : row ∘ c = restore y w := funext fun i => (read_layer _ _ _ _).2.2
  change ((closed ∘ c, strip (column ∘ c), strip (row ∘ c)),
      (column ∘ c) 0, (row ∘ c) 0, a) = ((p, u, w), x, y, a)
  rw [hp, hx, hy, strip_restore, strip_restore, restore, restore, walk_zero, walk_zero]

def coordinates (n : ℕ) : Chain n ≃ Visible n × Hidden n where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

theorem bool_card : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

theorem visible_card (n : ℕ) : Nat.card (Visible n) = 2 ^ (3 * n + 1) := by
  simp only [Visible, Nat.card_prod, Nat.card_fun, Nat.card_fin, bool_card]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

theorem hidden_card (n : ℕ) : Nat.card (Hidden n) = 2 ^ (n + 3) := by
  simp only [Hidden, Nat.card_prod, Nat.card_fun, Nat.card_fin, bool_card]
  rw [show n + 3 = n + 1 + 1 + 1 by omega, pow_succ, pow_succ]
  ring

end RecognitionPhysics.Derivation.Holography.CellCoordinates
