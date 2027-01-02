import RecognitionPhysics.Derivation.Foundation.Pauli.BlockSpan

/-!
# Integer encodings of the 1,024 products

Each product has 64 rows of 16 bytes.  The low byte of each word is the
first column, and 128 represents zero.  Widen each digit to 28 bits,
preserving the order of blocks, rows and columns.

The two local elaborators read the existing definitions and propose literal
lists.  The kernel verifies the decoding, the lengths and the widened values
by definitional equality.  No external data or evaluation oracle is required.
-/

namespace RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate
open NativeRetainedPauliCertificate

def base : ℕ := 268435456

def byte (a j : ℕ) : ℕ := Nat.shiftRight a (8*j) % 256

def widen (a : ℕ) : ℕ :=
  byte a 0 + base * (byte a 1 + base * (byte a 2 + base * (byte a 3 + base *
    (byte a 4 + base * (byte a 5 + base * (byte a 6 + base * (byte a 7 + base *
    (byte a 8 + base * (byte a 9 + base * (byte a 10 + base * (byte a 11 + base *
    (byte a 12 + base * (byte a 13 + base * (byte a 14 + base * (byte a 15)))))))))))))))

def wide : List ℕ → ℕ
  | [] => 0
  | x :: l => widen x + (wide l <<< 448)

def decode (xs : List ℕ) : BlockInt :=
  fun s i j => (↑(byte xs.toArray[s.val*16+i.val]! j.val) : ℤ) - 128

open Lean Elab Term Meta

private def sourceRows : TermElabM (Array Expr) := do
  let mut rows := #[]
  for i in [0:1024] do
    let suffix := ((toString (10000+i)).drop 1).toString
    let d ← getConstInfoDefn (Name.str (``basis).getPrefix ("basis_" ++ suffix))
    let .letE _ _ a _ _ := d.value | throwError "Expected explicit row words"
    unless a.isAppOfArity ``List.toArray 2 do throwError "Expected row list"
    rows := rows.push a.appArg!
  return rows

local elab "productRows%" : term => do
  let rows ← sourceRows
  mkListLit (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) rows.toList

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
noncomputable def rawRows : List (List ℕ) := productRows%

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem basis_raw (i : Fin 1024) : basis i = (rawRows.map decode).toArray[i.val]! := by rfl

local elab "productCodes%" : term => do
  let mut codes := #[]
  for row in (← sourceRows) do
    let mut tail := row
    let mut words := #[]
    for _ in [0:64] do
      let l ← whnf tail
      unless l.isAppOfArity ``List.cons 3 do throwError "Expected 64 words"
      let some n ← getNatValue? l.appFn!.appArg! | throwError "Expected an explicit word"
      words := words.push n
      tail := l.appArg!
    codes := codes.push (mkRawNatLit (wide words.toList))
  mkListLit (mkConst ``Nat) codes.toList

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem raw_shape : rawRows.length = 1024 ∧ rawRows.all (fun x => x.length == 64) = true := by
  constructor <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
noncomputable def packedRows : List ℕ := productCodes%

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem packed_raw : packedRows = rawRows.map wide := by rfl

end RecognitionPhysics.Derivation.Foundation.Pauli.ProductCertificate
