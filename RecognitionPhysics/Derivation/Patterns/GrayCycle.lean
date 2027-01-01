import Mathlib
import RecognitionPhysics.Derivation.Patterns

/-!
# A three-bit cycle

A Gray step changes exactly one bit. The example realizes the
eight-element lower bound on a cover of three-bit patterns.
-/

namespace RecognitionPhysics.Derivation
namespace Patterns

open Classical

def OneBitDiff {d : Nat} (p q : Pattern d) : Prop :=
  ∃! k : Fin d, p k ≠ q k

lemma OneBitDiff_symm {d : Nat} {p q : Pattern d} :
    OneBitDiff p q → OneBitDiff q p := by
  intro h
  rcases h with ⟨k, hk, hkuniq⟩
  refine ⟨k, ?_, ?_⟩
  · simpa [ne_comm] using hk
  · intro k' hk'

    have hk'' : p k' ≠ q k' := by simpa [ne_comm] using hk'
    exact hkuniq k' hk''

structure GrayCycle (d : Nat) where

  path : Fin (2 ^ d) → Pattern d

  inj : Function.Injective path

  oneBit_step : ∀ i : Fin (2 ^ d), OneBitDiff (path i) (path (i + 1))

structure GrayCover (d T : Nat) [NeZero T] where
  path : Fin T → Pattern d
  complete : Function.Surjective path
  oneBit_step : ∀ i : Fin T, OneBitDiff (path i) (path (i + 1))

theorem grayCover_min_ticks {d T : Nat} [NeZero T] (w : GrayCover d T) : 2 ^ d ≤ T :=
  Patterns.min_ticks_cover (d := d) (T := T) w.path w.complete

theorem grayCover_eight_tick_min {T : Nat} [NeZero T] (w : GrayCover 3 T) : 8 ≤ T := by
  simpa using (Patterns.eight_tick_min (T := T) w.path w.complete)

def pattern3 : Fin 8 → Pattern 3
| ⟨0, _⟩ => fun _ => false
| ⟨1, _⟩ => fun j => decide (j.val = 0)
| ⟨2, _⟩ => fun j => decide (j.val = 1)
| ⟨3, _⟩ => fun j => decide (j.val = 0 ∨ j.val = 1)
| ⟨4, _⟩ => fun j => decide (j.val = 2)
| ⟨5, _⟩ => fun j => decide (j.val = 0 ∨ j.val = 2)
| ⟨6, _⟩ => fun j => decide (j.val = 1 ∨ j.val = 2)
| ⟨7, _⟩ => fun _ => true

def gray8At : Fin 8 → Fin 8
| ⟨0, _⟩ => 0
| ⟨1, _⟩ => 1
| ⟨2, _⟩ => 3
| ⟨3, _⟩ => 2
| ⟨4, _⟩ => 6
| ⟨5, _⟩ => 7
| ⟨6, _⟩ => 5
| ⟨7, _⟩ => 4

def grayCycle3Path : Fin 8 → Pattern 3 :=
  fun i => pattern3 (gray8At i)

theorem gray8At_injective : Function.Injective gray8At := by
  intro i j h

  fin_cases i <;> fin_cases j <;> cases h <;> rfl

def toNat3 (p : Pattern 3) : ℕ :=
  (if p ⟨0, by decide⟩ then 1 else 0) +
  (if p ⟨1, by decide⟩ then 2 else 0) +
  (if p ⟨2, by decide⟩ then 4 else 0)

lemma toNat3_pattern3 (w : Fin 8) : toNat3 (pattern3 w) = w.val := by

  fin_cases w <;> decide

theorem pattern3_injective : Function.Injective pattern3 := by
  intro a b hab
  apply Fin.ext
  have hNat : toNat3 (pattern3 a) = toNat3 (pattern3 b) := congrArg toNat3 hab
  simpa [toNat3_pattern3] using hNat

theorem grayCycle3_injective : Function.Injective grayCycle3Path := by
  intro i j hij
  have h0 : gray8At i = gray8At j := pattern3_injective (by simpa [grayCycle3Path] using hij)
  exact gray8At_injective h0

theorem grayCycle3_bijective : Function.Bijective grayCycle3Path := by
  classical

  have hFin : Fintype.card (Fin 8) = 8 := by simp

  have hPat' : Fintype.card (Pattern 3) = 2 ^ 3 := by
    simpa using (Patterns.card_pattern 3)
  have hPow : (2 ^ 3 : Nat) = 8 := by decide
  have hPat : Fintype.card (Pattern 3) = 8 := by simpa [hPow] using hPat'
  have hcard : Fintype.card (Fin 8) = Fintype.card (Pattern 3) := by

    calc
      Fintype.card (Fin 8) = 8 := hFin
      _ = Fintype.card (Pattern 3) := by simpa [hPat]

  exact (Fintype.bijective_iff_injective_and_card grayCycle3Path).2 ⟨grayCycle3_injective, hcard⟩

theorem grayCycle3_surjective : Function.Surjective grayCycle3Path :=
  (grayCycle3_bijective).2

theorem grayCycle3_oneBit_step : ∀ i : Fin 8, OneBitDiff (grayCycle3Path i) (grayCycle3Path (i + 1)) := by
  intro i

  fin_cases i
  ·
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨2, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  ·
    refine ⟨⟨2, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢

def grayCycle3 : GrayCycle 3 :=
{ path := grayCycle3Path
, inj := grayCycle3_injective
, oneBit_step := grayCycle3_oneBit_step
}

theorem grayCycle3_period : (2 ^ 3) = 8 := by decide

def grayCover3 : GrayCover 3 8 :=
{ path := grayCycle3Path
, complete := grayCycle3_surjective
, oneBit_step := grayCycle3_oneBit_step
}

end Patterns
end RecognitionPhysics.Derivation
