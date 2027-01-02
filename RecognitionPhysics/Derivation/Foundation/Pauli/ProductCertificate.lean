import RecognitionPhysics.Derivation.Foundation.Pauli.ProductRows

/-!
# A sparse echelon certificate for the product table

Write a row as a signed integer polynomial evaluated at B = 2^28. A linear
combination costs 128 times the sum of the absolute coefficients. If the
cost is below B, every resulting coordinate has absolute value below B.
Then divisibility by B^r is equivalent to the first r coordinates vanishing.
The next nonzero coordinate gives a pivot. The final dimension argument
uses no assumption about triangularity of the coefficient lists themselves.
-/

namespace RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate
open NativeRetainedPauliCertificate

noncomputable section

def B : ℤ := base

/-- Evaluate the next n entries, starting at k, in increasing order of powers. -/
def pack (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | k, n+1 => v k + B * pack v (k+1) n

theorem pack_congr {v w : ℕ → ℤ} (n i j : ℕ)
    (h : ∀ t < n, v (i+t) = w (j+t)) :
    pack v i n = pack w j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, show v i = w j from h 0 (by omega), ih (i+1) (j+1)]
    intro t ht
    simpa [Nat.add_assoc, Nat.add_comm 1] using h (t+1) (by omega)

theorem pack_add_len (v : ℕ → ℤ) (i n m : ℕ) :
    pack v i (n+m) = pack v i n + B^n * pack v (i+n) m := by
  induction n generalizing i with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.succ_add, pack, pack, ih, pow_succ, show i+1+n = i+n.succ by omega]
    ring

theorem pack_sub (v w : ℕ → ℤ) (i n : ℕ) :
    pack (fun k => v k - w k) i n = pack v i n - pack w i n := by
  induction n generalizing i with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, pack, ih]; ring

theorem pack_comb (c : ℤ) (v w : ℕ → ℤ) (i n : ℕ) :
    pack (fun k => c * v k + w k) i n = c * pack v i n + pack w i n := by
  induction n generalizing i with
  | zero => simp [pack]
  | succ n ih => rw [pack, pack, pack, ih]; ring

def bytes (xs : List ℕ) (k : ℕ) : ℤ :=
  byte xs[k/16]! (k%16)

theorem pack_widen (a : ℕ) :
    pack (fun j => (byte a j : ℤ)) 0 16 = ↑(widen a) := by
  simp only [widen, Nat.cast_add, Nat.cast_mul]
  norm_num [pack, B]

set_option exponentiation.threshold 512 in
theorem pack_words (xs : List ℕ) :
    pack (bytes xs) 0 (16 * xs.length) = ↑(wide xs) := by
  induction xs with
  | nil => simp [pack, wide]
  | cons a xs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, pack_add_len, wide, Nat.shiftLeft_eq]
    have first : pack (bytes (a::xs)) 0 16 = ↑(widen a) := by
      rw [← pack_widen]
      apply pack_congr
      intro j hj
      simp [bytes, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    have later : pack (bytes (a::xs)) (0+16) (16*xs.length) = ↑(wide xs) := by
      rw [← ih]
      apply pack_congr
      intro j _
      simp only [bytes, Nat.zero_add, show (16+j)/16 = j/16+1 by omega,
        List.getElem!_cons_succ, show (16+j)%16 = j%16 by omega]
    rw [first, later, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [mul_comm (↑(wide xs) : ℤ)]
    rfl

def segment (n : ℕ) : Fin 4 := ⟨n / 256 % 4, Nat.mod_lt _ (by decide)⟩
def row (n : ℕ) : Fin 16 := ⟨n / 16 % 16, Nat.mod_lt _ (by decide)⟩
def col (n : ℕ) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def coord (M : BlockInt) (n : ℕ) : ℤ := M (segment n) (row n) (col n)

def offset : ℤ := pack (fun _ => 128) 0 1024

theorem coord_decode (xs : List ℕ) (k : ℕ) (hk : k < 1024) :
    coord (decode xs) k = bytes xs k - 128 := by
  have hx : k / 256 % 4 * 16 + k / 16 % 16 = k / 16 := by omega
  simp [coord, decode, segment, row, col, bytes, hx]

theorem pack_decode (xs : List ℕ) (hlen : xs.length = 64) :
    pack (coord (decode xs)) 0 1024 = ↑(wide xs) - offset := by
  have h := pack_words xs
  rw [hlen] at h
  unfold offset
  rw [← h, show 16*64 = 1024 from rfl, ← pack_sub]
  apply pack_congr
  intro j hj
  exact coord_decode xs _ (by omega)

theorem bound_decode (xs : List ℕ) (k : ℕ) :
    (coord (decode xs) k).natAbs ≤ 128 := by
  unfold coord decode byte
  have hb := Nat.mod_lt (Nat.shiftRight (xs.toArray[(segment k).val*16+(row k).val]!)
    (8*(col k).val)) (show 0 < 256 by decide)
  omega

/-- The strict bound prevents a nonzero low digit from disappearing into the next one. -/
theorem pack_dvd_iff (v : ℕ → ℤ) (k n r : ℕ) (hr : r ≤ n)
    (hb : ∀ j < n, (v (k+j)).natAbs < B.natAbs) :
    B^r ∣ pack v k n ↔ ∀ j < r, v (k+j) = 0 := by
  induction r generalizing k n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hb' : ∀ j < n, (v (k+1+j)).natAbs < B.natAbs := by
        intro j hj
        rw [show k+1+j = k+(j+1) by omega]
        exact hb _ (by omega)
      have tail := ih (k+1) n (by omega) hb'
      have bn : B ≠ 0 := by decide
      rw [pow_succ', pack]
      constructor
      · intro h
        have hdiv : B ∣ v k := by
          have hw := (dvd_mul_right B (B^r)).trans h
          simpa using dvd_sub hw (dvd_mul_right B (pack v (k+1) n))
        have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (hb 0 (by omega))
        rw [hz, zero_add, mul_dvd_mul_iff_left bn, tail] at h
        intro j hj
        cases j with
        | zero => exact hz
        | succ j =>
          rw [show k+j.succ = k+1+j by omega]
          exact h _ (by omega)
      · intro h
        rw [show v k = 0 from h 0 (by omega), zero_add, mul_dvd_mul_iff_left bn, tail]
        intro j hj
        rw [show k+1+j = k+(j+1) by omega]
        exact h _ (by omega)

/-- A pivot in the span at coordinate r. -/
def Pivot (S : Submodule ℂ ComplexBlocks) (r : ℕ) : Prop :=
  ∃ M : BlockInt, complexify M ∈ S ∧ (∀ j < r, coord M j = 0) ∧ coord M r ≠ 0

theorem independent (v : Fin 1024 → BlockInt)
    (zeros : ∀ i, ∀ j < i.val, coord (v i) j = 0)
    (diag : ∀ i, coord (v i) i.val ≠ 0) :
    LinearIndependent ℂ (fun i => complexify (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e := congrArg
      (fun M : ComplexBlocks => M (segment i.val) (row i.val) (col i.val)) h
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
      Pi.zero_apply, Matrix.zero_apply, smul_eq_mul, complexify_apply] at e
    change ∑ k, c k * (coord (v k) i.val : ℂ) = 0 at e
    rw [Finset.sum_eq_single i] at e
    · exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast diag i)
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with hj|hj
      · rw [ih j hj, zero_mul]
      · rw [zeros j i.val hj, Int.cast_zero, mul_zero]
    · simp

theorem span_top (S : Submodule ℂ ComplexBlocks)
    (pivots : ∀ i : Fin 1024, Pivot S i.val) : ⊤ ≤ S := by
  unfold Pivot at pivots
  choose v hm hz hd using pivots
  have full := (independent v hz hd).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, complexBlocks_finrank])
  rw [← full]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hm i

/-- A vector in the chosen span has the stated encoding and entry bound. -/
def Represents (S : Submodule ℂ ComplexBlocks) (value : ℤ) (cost : ℕ) : Prop :=
  ∃ M : BlockInt, complexify M ∈ S ∧ pack (coord M) 0 1024 = value ∧
    ∀ j, (coord M j).natAbs ≤ cost

theorem rep_zero (S : Submodule ℂ ComplexBlocks) : Represents S 0 0 := by
  have hz : ∀ n i : ℕ, pack (coord 0) i n = 0 := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro i
      rw [pack, ih]
      simp [coord]
  exact ⟨0, by simp, hz 1024 0, by simp [coord]⟩

theorem rep_comb {S : Submodule ℂ ComplexBlocks} {p q : ℤ} {a b : ℕ}
    (hp : Represents S p a) (hq : Represents S q b) (z : ℤ) :
    Represents S (z * p + q) (z.natAbs * a + b) := by
  obtain ⟨M, hm, rfl, hb⟩ := hp
  obtain ⟨N, hn, rfl, hc⟩ := hq
  have he : coord (z • M + N) = fun j => z * coord M j + coord N j := by
    funext j
    simp only [coord, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]
    simp
  refine ⟨z • M + N, ?_, ?_, ?_⟩
  · rw [map_add, map_zsmul]
    apply S.add_mem _ hn
    simpa only [Int.cast_smul_eq_zsmul] using S.smul_mem (z : ℂ) hm
  · rw [he, pack_comb]
  · rw [he]
    intro j
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (hc j))
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hb j)

def coeff (x : ℕ) : ℤ := (↑(x / 1024) : ℤ) - 32768

def cost : List ℕ → ℕ
  | [] => 0
  | x :: xs => (coeff x).natAbs * 128 + cost xs

def score (codes : ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => coeff x * codes (x % 1024) + score codes xs

theorem rep_score (S : Submodule ℂ ComplexBlocks) (codes : ℕ → ℤ)
    (h : ∀ i < 1024, Represents S (codes i) 128) (xs : List ℕ) :
    Represents S (score codes xs) (cost xs) := by
  induction xs with
  | nil => exact rep_zero S
  | cons x xs ih => exact rep_comb (h _ (Nat.mod_lt x (by decide))) ih (coeff x)

def unit (i : ℕ) : ℤ := ↑((1 : ℕ) <<< (28*i))

theorem unit_eq (i : ℕ) : unit i = B^i := by
  unfold unit B base
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  norm_num

def good (codes : ℕ → ℤ) (i : ℕ) (xs : List ℕ) : Bool :=
  let t := score codes xs
  (cost xs < base) && (t % unit i == 0) && (t % unit (i+1) != 0)

theorem pivot_of_good (S : Submodule ℂ ComplexBlocks) (codes : ℕ → ℤ)
    (h : ∀ i < 1024, Represents S (codes i) 128) (i : ℕ) (hi : i < 1024)
    (xs : List ℕ) (hg : good codes i xs = true) : Pivot S i := by
  obtain ⟨M, hm, he, hb⟩ := rep_score S codes h xs
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ← he, unit_eq] at hg
  obtain ⟨⟨hcost, hd⟩, hn⟩ := hg
  have bound : ∀ j < 1024, (coord M (0+j)).natAbs < B.natAbs :=
    fun j _ => (hb (0+j)).trans_lt hcost
  have hz := (pack_dvd_iff _ 0 1024 i (by omega) bound).mp (Int.dvd_of_emod_eq_zero hd)
  simp only [Nat.zero_add] at hz
  refine ⟨M, hm, hz, ?_⟩
  intro h0
  apply hn
  apply Int.emod_eq_zero_of_dvd
  apply (pack_dvd_iff _ 0 1024 (i+1) (by omega) bound).mpr
  intro j hj
  rw [Nat.zero_add]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
  · exact h0
  · exact hz j hj'


/-- The offset for 1,024 digits, each biased by 128. -/
def center : ℤ := ↑(((((1 : ℕ) <<< 28672) - 1) / (base-1)) * 128)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem offset_eq : offset = center := by decide +kernel

/-- The code stores an index in the low ten bits and a coefficient biased by
32768 in the next sixteen.  Consecutive terms occupy 26 bits each. -/
def terms : ℕ → ℕ → List ℕ
  | _, 0 => []
  | x, n+1 => x % 67108864 :: terms (x >>> 26) n

def checkRows (codes : ℕ → ℤ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | i, r :: rs => good codes i (terms r.2 r.1) && checkRows codes (i+1) rs

def valid (codes : ℕ → ℤ) (lo hi : ℕ) (rs : List (ℕ × ℕ)) : Bool :=
  (lo + rs.length == hi) && checkRows codes lo rs

def Covers (S : Submodule ℂ ComplexBlocks) (lo hi : ℕ) : Prop :=
  ∀ i < 1024, lo ≤ i → i < hi → Pivot S i

theorem Covers.append {S : Submodule ℂ ComplexBlocks} {lo mid hi : ℕ}
    (h : Covers S lo mid) (g : Covers S mid hi) : Covers S lo hi := by
  intro i hi' hl hu
  rcases lt_or_ge i mid with hm|hm
  · exact h i hi' hl hm
  · exact g i hi' hm hu

theorem covers_of_valid (S : Submodule ℂ ComplexBlocks) (codes : ℕ → ℤ)
    (h : ∀ i < 1024, Represents S (codes i) 128)
    (lo hi : ℕ) (rs : List (ℕ × ℕ)) (hv : valid codes lo hi rs = true) :
    Covers S lo hi := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨rfl, hcheck⟩ := hv
  intro i hi hlo hhi
  induction rs generalizing lo with
  | nil => simp at hhi; omega
  | cons r rs ih =>
    rw [checkRows, Bool.and_eq_true] at hcheck
    rcases Nat.eq_or_lt_of_le hlo with rfl|hl
    · exact pivot_of_good S codes h lo hi _ hcheck.1
    · rw [List.length_cons] at hhi
      apply ih (lo+1) hcheck.2 (by omega) (by omega)

/- A balanced lookup avoids scanning the whole list for every term.
   The two equalities below verify both the order and all branch lengths. -/
inductive Lookup where
  | leaf (n : ℕ)
  | branch (split : ℕ) (left right : Lookup)

def Lookup.read : Lookup → ℕ → ℕ
  | .leaf n, _ => n
  | .branch m l r, i => if i < m then l.read i else r.read (i-m)

def Lookup.values : Lookup → List ℕ
  | .leaf n => [n]
  | .branch _ l r => l.values ++ r.values

def Lookup.sized : Lookup → Bool
  | .leaf _ => true
  | .branch m l r => (l.values.length == m) && l.sized && r.sized

theorem Lookup.read_eq (t : Lookup) (ht : t.sized = true) (i : ℕ)
    (hi : i < t.values.length) : t.read i = t.values[i] := by
  induction t generalizing i with
  | leaf n =>
    simp [values] at hi
    simp [values, read, hi]
  | branch m l r ihl ihr =>
    simp only [sized, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨rfl, hl⟩, hr⟩ := ht
    simp only [values, List.length_append] at hi
    change _ = (l.values ++ r.values)[i]'(by simpa only [List.length_append] using hi)
    rw [read]
    split
    · rename_i h
      rw [List.getElem_append_left h]
      exact ihl hl i h
    · rename_i h
      rw [List.getElem_append_right (Nat.le_of_not_lt h)]
      exact ihr hr _ (by omega)

section
open Lean Elab Term Meta

local elab "productTree%" : term => do
  let mut tail := (← getConstInfoDefn ``packedRows).value
  let mut nodes := #[]
  for _ in [0:1024] do
    let l ← whnf tail
    unless l.isAppOfArity ``List.cons 3 do throwError "Expected 1024 explicit codes"
    nodes := nodes.push (mkApp (mkConst ``Lookup.leaf) l.appFn!.appArg!)
    tail := l.appArg!
  for k in [0:10] do
    let mut next := #[]
    for j in [0:nodes.size/2] do
      next := next.push (mkApp3 (mkConst ``Lookup.branch) (mkRawNatLit (2^k))
        nodes[2*j]! nodes[2*j+1]!)
    nodes := next
  return nodes[0]!

set_option maxHeartbeats 1000000 in
noncomputable def table : Lookup := productTree%
end

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem table_eq : table.values = packedRows := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem table_sized : table.sized = true := by rfl

def codes (i : ℕ) : ℤ := (table.read i : ℤ) - center

def productSpan : Submodule ℂ ComplexBlocks :=
  Submodule.span ℂ (Set.range fun i => complexify (basis i))

theorem rep_decode {S : Submodule ℂ ComplexBlocks} {xs : List ℕ} (hlen : xs.length = 64)
    (hm : complexify (decode xs) ∈ S) : Represents S (↑(wide xs) - offset) 128 :=
  ⟨decode xs, hm, pack_decode xs hlen, bound_decode xs⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem product_rep (i : ℕ) (hi : i < 1024) : Represents productSpan (codes i) 128 := by
  have hm : complexify (basis ⟨i, hi⟩) ∈ productSpan :=
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hil : i < rawRows.length := by rw [raw_shape.1]; exact hi
  have hlen : rawRows[i].length = 64 := by
    have h := List.all_eq_true.mp raw_shape.2 _ (List.getElem_mem hil)
    exact beq_iff_eq.mp h
  have hi' : i < table.values.length := by
    rw [table_eq, packed_raw, List.length_map]
    exact hil
  rw [basis_raw, List.getElem!_toArray,
    getElem!_pos (rawRows.map decode) i (by simpa only [List.length_map] using hil),
    List.getElem_map] at hm
  unfold codes
  rw [Lookup.read_eq table table_sized i hi', ← getElem!_pos table.values i hi',
    table_eq, packed_raw, getElem!_pos (rawRows.map wide) i
      (by simpa only [List.length_map] using hil), List.getElem_map, ← offset_eq]
  exact rep_decode hlen hm

end

end RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate
