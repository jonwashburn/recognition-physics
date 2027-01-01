import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus

theorem nonneg_iff_toNat_le (z : SignedOrbit) :
    SignedOrbit.nonneg z ↔ z.neg.toNat ≤ z.pos.toNat := by
  unfold SignedOrbit.nonneg
  constructor
  · rintro ⟨k, hk⟩
    rw [SignedOrbit.balanced_iff_toNat_eq] at hk
    have hp : (SignedOrbit.ofOrbit k).pos = k := rfl
    have hn : (SignedOrbit.ofOrbit k).neg = DistinctionNat.zero := rfl
    rw [hp, hn, DistinctionNat.toNat_zero] at hk
    omega
  · intro h
    refine ⟨DistinctionNat.ofNat (z.pos.toNat - z.neg.toNat), ?_⟩
    rw [SignedOrbit.balanced_iff_toNat_eq]
    have hp : (SignedOrbit.ofOrbit (DistinctionNat.ofNat (z.pos.toNat - z.neg.toNat))).pos
        = DistinctionNat.ofNat (z.pos.toNat - z.neg.toNat) := rfl
    have hn : (SignedOrbit.ofOrbit (DistinctionNat.ofNat (z.pos.toNat - z.neg.toNat))).neg
        = DistinctionNat.zero := rfl
    rw [hp, hn, DistinctionNat.toNat_zero, DistinctionNat.toNat_ofNat]
    omega

theorem leq_eq_true_iff_cf (a b : DistinctionNat) :
    DistinctionNat.leq a b = true ↔ a.toNat ≤ b.toNat := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩
      | succ b => exact ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | succ a ih =>
      cases b with
      | zero =>
          constructor
          · intro h
            exact absurd h Bool.false_ne_true
          · intro h
            rw [DistinctionNat.toNat_succ, DistinctionNat.toNat_zero] at h
            exact absurd h (Nat.not_succ_le_zero _)
      | succ b =>
          have hstep : DistinctionNat.leq (DistinctionNat.succ a) (DistinctionNat.succ b)
              = DistinctionNat.leq a b := rfl
          rw [hstep, ih, DistinctionNat.toNat_succ, DistinctionNat.toNat_succ]
          exact Nat.succ_le_succ_iff.symm

theorem nonnegFlag_iff_nonneg_cf (z : SignedOrbit) :
    z.nonnegFlag = true ↔ SignedOrbit.nonneg z := by
  rw [nonneg_iff_toNat_le]
  unfold SignedOrbit.nonnegFlag
  rw [leq_eq_true_iff_cf]

theorem le_iff_toNat_cf (a b : SignedOrbit) :
    SignedOrbit.le a b ↔ b.neg.toNat + a.pos.toNat ≤ b.pos.toNat + a.neg.toNat := by
  unfold SignedOrbit.le
  rw [nonneg_iff_toNat_le]
  have hp : (SignedOrbit.sub b a).pos = b.pos + a.neg := rfl
  have hn : (SignedOrbit.sub b a).neg = b.neg + a.pos := rfl
  rw [hp, hn, DistinctionNat.toNat_add, DistinctionNat.toNat_add]

theorem le_iff_nonnegFlag_sub_cf (a b : SignedOrbit) :
    SignedOrbit.le a b ↔ (SignedOrbit.sub b a).nonnegFlag = true := by
  unfold SignedOrbit.le
  rw [nonnegFlag_iff_nonneg_cf]

theorem le_refl_cf (a : SignedOrbit) : SignedOrbit.le a a := by
  rw [le_iff_toNat_cf]; omega

theorem le_trans_cf (a b c : SignedOrbit)
    (hab : SignedOrbit.le a b) (hbc : SignedOrbit.le b c) : SignedOrbit.le a c := by
  rw [le_iff_toNat_cf] at hab hbc ⊢; omega

theorem le_total_cf (a b : SignedOrbit) :
    SignedOrbit.le a b ∨ SignedOrbit.le b a := by
  rw [le_iff_toNat_cf, le_iff_toNat_cf]; omega

theorem le_antisymm_balanced_cf (a b : SignedOrbit)
    (hab : SignedOrbit.le a b) (hba : SignedOrbit.le b a) : SignedOrbit.balanced a b := by
  rw [le_iff_toNat_cf] at hab hba
  rw [SignedOrbit.balanced_iff_toNat_eq]
  omega

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree
