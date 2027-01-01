import RecognitionPhysics.Derivation.Holography.PairRecords

namespace RecognitionPhysics.Derivation.Holography.PairSeams

open RecognitionPhysics.Holography.CellGluedPair
open CellCoordinates ChainRecords ChainSeams PairCoordinates PairRecords

theorem seam_equations {c : CellPairCfg} {a b u v w z r s t q : Bool}
    (h : faceRecord c = [a, b, u, v, w, z, r, s, t, q]) :
    seamClosed c = (a ^^ u ^^ v) ∧ seamClosed c = (a ^^ w ^^ z) ∧
    seamClosed c = (b ^^ r ^^ s) ∧ seamClosed c = (b ^^ t ^^ q) := by
  let k := ten a b u v w z r s t q
  have hk : Valid k := (image_iff _).mp ((list_mem _).mp ⟨c, h⟩)
  have he : (u ^^ v) = (w ^^ z) ∧ (r ^^ s) = (t ^^ q) ∧
      (a ^^ u ^^ v) = (b ^^ r ^^ s) := (valid_pair k).mp hk
  have hs : seamClosed c = (a ^^ u ^^ v) := by
    rw [← readSeam_faceRecord, h]
    rfl
  have ht := hs.trans he.2.2
  exact ⟨hs, by rw [hs, Bool.xor_assoc, he.1, Bool.xor_assoc],
    ht, by rw [ht, Bool.xor_assoc, he.2.1, Bool.xor_assoc]⟩

theorem seam_list (b : Set.range (external (n := 2))) :
    readSeam (listEquiv b).1 = readSeams (n := 1) b.1 0 := by
  obtain ⟨b, c, rfl⟩ := b
  obtain ⟨d, rfl⟩ := layers.surjective c
  change readSeam (asList (external (layers d))) = readSeams (external (layers d)) 0
  rw [asList_external, readSeam_faceRecord, seams_readable, seam_exact]

theorem profile_one (p : Fin 1 → Bool) (s : Bool) : p = (fun _ => s) ↔ p 0 = s := by
  constructor
  · exact fun h => congrFun h 0
  · intro h
    funext i
    fin_cases i
    exact h

def seamRecords (s : Bool) :
    {xs : Set.range faceRecord // readSeam xs.1 = s} ≃ Rest 1 :=
  (Equiv.subtypeEquiv listEquiv
    (p := fun b => readSeams (n := 1) b.1 = fun _ => s)
    (q := fun xs => readSeam xs.1 = s)
    (fun b => by simp only [profile_one, seam_list])).symm.trans (recordsFor (fun _ => s))

def seamStates (s : Bool) :
    {c : CellPairCfg // seamClosed c = s} ≃ Rest 1 × Hidden 2 :=
  (Equiv.subtypeEquiv layers (p := fun c => seamClosed c = s)
    (q := fun d => seams (n := 1) d = fun _ => s)
    (fun c => by simp only [profile_one, seam_exact])).trans (chainsFor (fun _ => s))

theorem records_per_seam (s : Bool) :
    Nat.card {xs : Set.range faceRecord // readSeam xs.1 = s} = 64 := by
  rw [Nat.card_congr (seamRecords s), rest_card]
  rfl

theorem states_per_seam (s : Bool) :
    Nat.card {c : CellPairCfg // seamClosed c = s} = 2048 := by
  rw [Nat.card_congr (seamStates s), Nat.card_prod, rest_card, hidden_card]
  rfl

end RecognitionPhysics.Derivation.Holography.PairSeams
