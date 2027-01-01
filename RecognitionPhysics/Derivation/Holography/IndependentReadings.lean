import RecognitionPhysics.Derivation.Holography.PairRecords

namespace RecognitionPhysics.Derivation.Holography.IndependentReadings

open RecognitionPhysics.Holography.CellGluedPair
open CellCoordinates ChainRecords PairCoordinates PairRecords

/-- The left end and the first three sides of every cell. -/
abbrev Selected (n : ℕ) := Bool × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)

def select {n : ℕ} (b : Boundary n) : Selected n :=
  (b.1, fun i => (b.2.2 i).1, fun i => (b.2.2 i).2.1, fun i => (b.2.2 i).2.2.1)

def selectedBits (n : ℕ) : Visible n ≃ Selected n where
  toFun v := select (pack v)
  invFun t := (walk t.1 (fun i => t.2.1 i ^^ t.2.2.1 i), t.2.1, t.2.2.2)
  left_inv v := read_pack v
  right_inv t := by
    simp only [select, pack, assemble, differences_walk, walk_zero, ← Bool.xor_assoc,
      Bool.xor_self, Bool.false_xor]

def independent (n : ℕ) : Set.range (external (n := n)) ≃ Selected n :=
  (imageEquiv n).symm.trans (selectedBits n)

theorem independent_eq {n : ℕ} (b : Set.range (external (n := n))) :
    independent n b = select b.1 := by
  change select (pack (read b.1)) = select b.1
  rw [pack_read ((image_iff _).mp b.2)]

def stateBits (n : ℕ) : Chain n ≃ Selected n × Hidden n :=
  (coordinates n).trans (Equiv.prodCongr (selectedBits n) (Equiv.refl _))

theorem stateBits_eq {n : ℕ} (c : Chain n) :
    stateBits n c = (select (external c), (encode c).2) := by
  rw [external_eq]
  rfl

abbrev Seven := Bool × Bool × Bool × Bool × Bool × Bool × Bool

def reorder : Selected 2 ≃ Seven where
  toFun d := (d.1, d.2.1 0, d.2.2.1 0, d.2.2.2 0, d.2.1 1, d.2.2.1 1, d.2.2.2 1)
  invFun t := (t.1, ![t.2.1, t.2.2.2.2.1], ![t.2.2.1, t.2.2.2.2.2.1],
              ![t.2.2.2.1, t.2.2.2.2.2.2])
  left_inv d := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Every assignment of these seven external readings extends uniquely. -/
def sevenReadings : Set.range faceRecord ≃ Seven := listEquiv.symm.trans
  ((independent 2).trans reorder)

theorem sevenReadings_eq {a b u v w z r s t q : Bool}
    (h : [a, b, u, v, w, z, r, s, t, q] ∈ Set.range faceRecord) :
    sevenReadings ⟨[a, b, u, v, w, z, r, s, t, q], h⟩ = (a, u, v, w, r, s, t) := by
  unfold sevenReadings
  rw [Equiv.trans_apply, Equiv.trans_apply, independent_eq]
  rfl

def pairBits : CellPairCfg ≃ Seven × Hidden 2 :=
  layers.trans ((stateBits 2).trans (Equiv.prodCongr reorder (Equiv.refl _)))

theorem pairBits_eq (c : CellPairCfg) :
    pairBits c = (sevenReadings ⟨faceRecord c, c, rfl⟩,
      vbit c 0 ^^ vbit c 2, vbit c 0 ^^ vbit c 1, ![vbit c 0, vbit c 4, vbit c 8]) := by
  have h : (⟨faceRecord c, c, rfl⟩ : Set.range faceRecord) =
      listEquiv ⟨external (layers c), layers c, rfl⟩ := Subtype.ext (asList_external c).symm
  rw [h, sevenReadings, Equiv.trans_apply, listEquiv.symm_apply_apply,
      Equiv.trans_apply, independent_eq]
  unfold pairBits
  rw [Equiv.trans_apply, Equiv.trans_apply, stateBits_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext i
  fin_cases i <;> rfl

end RecognitionPhysics.Derivation.Holography.IndependentReadings
