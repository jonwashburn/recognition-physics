import RecognitionPhysics.Derivation.Holography.ChainRecords

namespace RecognitionPhysics.Derivation.Holography.ChainSeams

open CellCoordinates ChainRecords

abbrev Rest (n : ℕ) := Bool × Bool × (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)

def splitEnds (n : ℕ) : (Fin (n + 2) → Bool) ≃ Bool × Bool × (Fin n → Bool) :=
  (Fin.consEquiv (fun _ : Fin (n + 2) => Bool)).symm.trans
    (Equiv.prodCongr (Equiv.refl Bool) (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).symm)

def rearrange {A B C D : Type} :
    (A × B × C) × D ≃ C × A × B × D where
  toFun v := (v.1.2.2, v.1.1, v.1.2.1, v.2)
  invFun w := ((w.2.1, w.2.2.1, w.1), w.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitVisible (n : ℕ) : Visible (n + 1) ≃ (Fin n → Bool) × Rest n :=
  (Equiv.prodCongr (splitEnds n) (Equiv.refl _)).trans rearrange

def splitRecords (n : ℕ) :
    Set.range (external (n := n + 1)) ≃ (Fin n → Bool) × Rest n :=
  (imageEquiv (n + 1)).symm.trans (splitVisible n)

def splitChain (n : ℕ) : Chain (n + 1) ≃ (Fin n → Bool) × Rest n × Hidden (n + 1) :=
  (coordinates (n + 1)).trans ((Equiv.prodCongr (splitVisible n) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

variable {n : ℕ}

def seams (c : Chain (n + 1)) (i : Fin n) := closed (c i.castSucc.succ)

def readSeams (b : Boundary (n + 1)) (i : Fin n) := (read b).1 i.castSucc.succ

theorem seams_readable (c : Chain (n + 1)) : readSeams (external c) = seams c := by
  funext i
  exact every_layer_readable c i.castSucc.succ

theorem split_chain_seams (c : Chain (n + 1)) : (splitChain n c).1 = seams c := rfl

theorem split_record_seams (b : Set.range (external (n := n + 1))) :
    (splitRecords n b).1 = readSeams b.1 := rfl

def firstFiber {X A B : Type} (e : X ≃ A × B) (a : A) : {x : X // (e x).1 = a} ≃ B where
  toFun x := (e x.1).2
  invFun b := ⟨e.symm (a, b), congrArg Prod.fst (e.apply_symm_apply _)⟩
  left_inv x := by
    apply Subtype.ext
    change e.symm (a, (e x.1).2) = x.1
    exact (congrArg (fun t => e.symm (t, (e x.1).2)) x.2.symm).trans (e.symm_apply_apply _)
  right_inv b := congrArg Prod.snd (e.apply_symm_apply (a, b))

def recordsFor (s : Fin n → Bool) :
    {b : Set.range (external (n := n + 1)) // readSeams b.1 = s} ≃ Rest n :=
  firstFiber (splitRecords n) s

def chainsFor (s : Fin n → Bool) :
    {c : Chain (n + 1) // seams c = s} ≃ Rest n × Hidden (n + 1) :=
  firstFiber (splitChain n) s

theorem every_profile (s : Fin n → Bool) : ∃ c : Chain (n + 1), seams c = s := by
  let c := (chainsFor s).symm ((false, false, fun _ => false, fun _ => false), zeroHidden _)
  exact ⟨c.1, c.2⟩

theorem rest_card (n : ℕ) : Nat.card (Rest n) = 2 ^ (2 * n + 4) := by
  simp only [Rest, Nat.card_prod, Nat.card_fun, Nat.card_fin, bool_card]
  rw [show 2 * n + 4 = (n + 1) + (n + 1) + 1 + 1 by omega, pow_succ, pow_succ, pow_add]
  ring

theorem records_per_profile (s : Fin n → Bool) :
    Nat.card {b : Set.range (external (n := n + 1)) // readSeams b.1 = s} = 2 ^ (2 * n + 4) :=
  (Nat.card_congr (recordsFor s)).trans (rest_card n)

theorem chains_per_profile (s : Fin n → Bool) :
    Nat.card {c : Chain (n + 1) // seams c = s} = 2 ^ (3 * n + 8) := by
  rw [Nat.card_congr (chainsFor s), Nat.card_prod, rest_card, hidden_card, ← pow_add]
  congr 1
  omega

end RecognitionPhysics.Derivation.Holography.ChainSeams
