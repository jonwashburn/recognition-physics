import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder

namespace RecognitionPhysics.Derivation.PRCGrow.EtaCompletionM0a

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus

def crossDiff (a b : RatioOrbit) : ℤ :=
  a.num.toInt * (b.den.toNat : ℤ) - b.num.toInt * (a.den.toNat : ℤ)

theorem crossDiff_self (a : RatioOrbit) : crossDiff a a = 0 := by
  unfold crossDiff
  omega

theorem crossDiff_of_crossEq (a b : RatioOrbit) (h : RatioOrbit.crossEq a b) :
    crossDiff a b = 0 := by
  rw [RatioOrbit.crossEq_iff_toIntCross] at h
  unfold crossDiff
  omega

theorem crossDiff_swap (a b : RatioOrbit) : crossDiff b a = -crossDiff a b := by
  unfold crossDiff
  ring

theorem crossDiff_triangle_id (a b c : RatioOrbit) :
    crossDiff a c * (b.den.toNat : ℤ) =
      crossDiff a b * (c.den.toNat : ℤ) + crossDiff b c * (a.den.toNat : ℤ) := by
  unfold crossDiff
  ring

structure RegularSeq where
  seq : ℕ → RatioOrbit
  regular : ∀ m n : ℕ,
    Int.natAbs (crossDiff (seq m) (seq n)) * (m + 1) * (n + 1) ≤
    (m + n + 2) * (seq m).den.toNat * (seq n).den.toNat

def equiv (s t : RegularSeq) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
    Int.natAbs (crossDiff (s.seq n) (t.seq n)) * (k + 1) ≤
    (s.seq n).den.toNat * (t.seq n).den.toNat

theorem eta_regular (q : RatioOrbit) (m n : ℕ) :
  Int.natAbs (crossDiff q q) * (m + 1) * (n + 1) ≤
  (m + n + 2) * q.den.toNat * q.den.toNat := by
  rw [crossDiff_self, Int.natAbs_zero, Nat.zero_mul, Nat.zero_mul]
  exact Nat.zero_le _

def eta (q : RatioOrbit) : RegularSeq :=
  ⟨fun _ => q, fun m n => eta_regular q m n⟩

theorem eta_seq (q : RatioOrbit) (n : ℕ) : (eta q).seq n = q := by
  rfl

theorem equiv_refl (s : RegularSeq) : equiv s s := by
  intro k
  refine ⟨0, ?_⟩
  intro n _
  rw [crossDiff_self, Int.natAbs_zero, Nat.zero_mul]
  exact Nat.zero_le _

theorem equiv_symm {s t : RegularSeq} (h : equiv s t) : equiv t s := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, ?_⟩
  intro n hn
  have hcd : crossDiff (t.seq n) (s.seq n) = -crossDiff (s.seq n) (t.seq n) :=
    crossDiff_swap (s.seq n) (t.seq n)
  rw [hcd, Int.natAbs_neg, Nat.mul_comm (t.seq n).den.toNat (s.seq n).den.toNat]
  exact hN n hn

theorem equiv_trans {s t u : RegularSeq}
    (hst : equiv s t) (htu : equiv t u) : equiv s u := by
  intro k
  obtain ⟨N₁, hN₁⟩ := hst (2 * k + 1)
  obtain ⟨N₂, hN₂⟩ := htu (2 * k + 1)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn₁ : n ≥ N₁ := le_trans (Nat.le_max_left N₁ N₂) hn
  have hn₂ : n ≥ N₂ := le_trans (Nat.le_max_right N₁ N₂) hn

  set A := s.seq n with hA
  set B := t.seq n with hB
  set C := u.seq n with hC

  have h1 : (crossDiff A B).natAbs * (2 * k + 1 + 1) ≤ A.den.toNat * B.den.toNat := by
    have h := hN₁ n hn₁; rw [← hA, ← hB] at h; exact h
  have h2 : (crossDiff B C).natAbs * (2 * k + 1 + 1) ≤ B.den.toNat * C.den.toNat := by
    have h := hN₂ n hn₂; rw [← hB, ← hC] at h; exact h

  have hdBpos : 0 < B.den.toNat := Nat.pos_of_ne_zero B.den_toNat_ne_zero

  have hid : crossDiff A C * (B.den.toNat : ℤ) =
      crossDiff A B * (C.den.toNat : ℤ) + crossDiff B C * (A.den.toNat : ℤ) :=
    crossDiff_triangle_id A B C
  have heq := congrArg Int.natAbs hid
  have hnatB : ((B.den.toNat : ℤ)).natAbs = B.den.toNat := Int.natAbs_natCast _
  have hnatC : ((C.den.toNat : ℤ)).natAbs = C.den.toNat := Int.natAbs_natCast _
  have hnatA : ((A.den.toNat : ℤ)).natAbs = A.den.toNat := Int.natAbs_natCast _
  have hL : (crossDiff A C * (B.den.toNat : ℤ)).natAbs
      = (crossDiff A C).natAbs * B.den.toNat := by
    rw [Int.natAbs_mul, hnatB]
  have hR : (crossDiff A B * (C.den.toNat : ℤ) + crossDiff B C * (A.den.toNat : ℤ)).natAbs
      ≤ (crossDiff A B).natAbs * C.den.toNat + (crossDiff B C).natAbs * A.den.toNat := by
    refine le_trans (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, hnatC, hnatA]
  have htriN : (crossDiff A C).natAbs * B.den.toNat
      ≤ (crossDiff A B).natAbs * C.den.toNat + (crossDiff B C).natAbs * A.den.toNat := by
    rw [hL] at heq; rw [heq]; exact hR

  set cAC := (crossDiff A C).natAbs with hcAC
  set cAB := (crossDiff A B).natAbs with hcAB
  set cBC := (crossDiff B C).natAbs with hcBC
  set dA := A.den.toNat with hdA
  set dB := B.den.toNat with hdB
  set dC := C.den.toNat with hdC
  set two := 2 * k + 1 + 1 with htwo_def

  have e1 : cAB * two * dC ≤ dA * dB * dC := Nat.mul_le_mul_right dC h1
  have e2 : cBC * two * dA ≤ dB * dC * dA := Nat.mul_le_mul_right dA h2
  have base : cAC * dB * two ≤ (cAB * dC + cBC * dA) * two := Nat.mul_le_mul_right two htriN
  have expand : (cAB * dC + cBC * dA) * two = cAB * two * dC + cBC * two * dA := by ring
  have chain : cAC * dB * two ≤ dA * dB * dC + dB * dC * dA := by
    rw [expand] at base; exact le_trans base (add_le_add e1 e2)

  have htwo : two = 2 * (k + 1) := by rw [htwo_def]; ring
  have lhs_eq : cAC * dB * two = cAC * (k + 1) * (2 * dB) := by rw [htwo]; ring
  have rhs_eq : dA * dB * dC + dB * dC * dA = dA * dC * (2 * dB) := by ring
  have cancel_in : cAC * (k + 1) * (2 * dB) ≤ dA * dC * (2 * dB) := by
    rw [← lhs_eq, ← rhs_eq]; exact chain
  have hpos : 0 < 2 * dB := by rw [hdB]; omega
  exact Nat.le_of_mul_le_mul_right cancel_in hpos

theorem eta_respects_crossEq (q r : RatioOrbit) (h : RatioOrbit.crossEq q r) :
  equiv (eta q) (eta r) := by
  intro k
  refine ⟨0, ?_⟩
  intro n _
  rw [eta_seq q n, eta_seq r n, crossDiff_of_crossEq q r h,
    Int.natAbs_zero, Nat.zero_mul]
  exact Nat.zero_le _

theorem equiv_equivalence : Equivalence equiv where
  refl := equiv_refl
  symm := equiv_symm
  trans := equiv_trans

def equivSetoid : Setoid RegularSeq where
  r := equiv
  iseqv := equiv_equivalence

def RealDelta : Type :=
  Quot equivSetoid

namespace RealDelta

def mk (s : RegularSeq) : RealDelta :=
  Quot.mk equivSetoid s

theorem mk_eq_mk_of_equiv {s t : RegularSeq} (h : equiv s t) : mk s = mk t :=
  Quot.sound h

end RealDelta

def etaQ : PRCRat → RealDelta :=
  Quot.lift (fun q => RealDelta.mk (eta q))
    (fun q r h => RealDelta.mk_eq_mk_of_equiv (eta_respects_crossEq q r h))

@[simp] theorem etaQ_mk (q : RatioOrbit) :
    etaQ (PRCRat.mk q) = RealDelta.mk (eta q) := rfl

theorem crossEq_of_equiv_eta {q r : RatioOrbit}
    (h : equiv (eta q) (eta r)) : RatioOrbit.crossEq q r := by
  set k := q.den.toNat * r.den.toNat with hk
  obtain ⟨N, hN⟩ := h k
  have hbound := hN N (Nat.le_refl N)
  rw [eta_seq q N, eta_seq r N, ← hk] at hbound

  have hzero : (crossDiff q r).natAbs = 0 := by
    by_contra hne
    have hone : 1 ≤ (crossDiff q r).natAbs := Nat.pos_of_ne_zero hne
    have : k + 1 ≤ (crossDiff q r).natAbs * (k + 1) := by
      calc k + 1 = 1 * (k + 1) := (Nat.one_mul _).symm
        _ ≤ (crossDiff q r).natAbs * (k + 1) := Nat.mul_le_mul_right (k + 1) hone
    exact absurd (le_trans this hbound) (by omega)
  have hcd : crossDiff q r = 0 := Int.natAbs_eq_zero.mp hzero
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold crossDiff at hcd
  omega

theorem etaQ_injective : Function.Injective etaQ := by
  intro a b h
  induction a using Quot.ind with
  | mk q =>
    induction b using Quot.ind with
    | mk r =>
      have hq : RealDelta.mk (eta q) = RealDelta.mk (eta r) := h
      have hequiv : equiv (eta q) (eta r) := by
        have := Quot.eqvGen_exact hq

        exact (Equivalence.eqvGen_iff equiv_equivalence).mp this
      exact Quot.sound (crossEq_of_equiv_eta hequiv)

end RecognitionPhysics.Derivation.PRCGrow.EtaCompletionM0a
