import Mathlib

/-!
# The eight-step Gray cycle on three bits

For three binary coordinates there are eight configurations. This module
proves two things about walks through them.

* **Lower bound.** Any pass that visits every `d`-bit pattern has at least
  `2 ^ d` steps (`min_ticks_cover`); for three bits that is `8`
  (`eight_tick_min`, `grayCover_eight_tick_min`).
* **The bound is attained by a one-bit-per-step closed walk.** The explicit
  sequence `0, 1, 3, 2, 6, 7, 5, 4` visits all eight 3-bit patterns once,
  changes exactly one bit at every step, and its last pattern differs from
  its first in exactly one bit, so the walk closes (`grayCycle3`,
  `grayCycle3_bijective`, `grayCycle3_oneBit_step`).

`eight_is_minimal_gray_period` puts the two together: a closed one-bit walk
covering all 3-bit patterns exists with period `8`, and none has a shorter
period.

Everything here is finite combinatorics. The counting uses cardinality of
finite types; the cycle is checked case by case.
-/

namespace RecognitionPhysics
namespace Forcing
namespace EightTick

open Classical
open Function

/-! ## Patterns and the counting bound -/

/-- A `d`-bit pattern. -/
@[simp] def Pattern (d : Nat) := (Fin d → Bool)

instance instFintypePattern (d : Nat) : Fintype (Pattern d) := by
  dsimp [Pattern]
  infer_instance

/-- There are `2 ^ d` patterns on `d` bits. -/
lemma card_pattern (d : Nat) : Fintype.card (Pattern d) = 2 ^ d := by
  classical
  simp [Pattern, Fintype.card_fin] at*

/-- No map from fewer than `2 ^ d` steps reaches every `d`-bit pattern. -/
lemma no_surj_small (T d : Nat) (hT : T < 2 ^ d) :
  ¬ ∃ f : Fin T → Pattern d, Function.Surjective f := by
  classical
  intro h; rcases h with ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have hginj : Injective g := by
    intro y₁ y₂ hgy
    have : f (g y₁) = f (g y₂) := by simp [hgy]
    simpa [RightInverse, hg y₁, hg y₂] using this
  have hcard : Fintype.card (Pattern d) ≤ Fintype.card (Fin T) :=
    Fintype.card_le_of_injective _ hginj
  have : 2 ^ d ≤ T := by
    simpa [Fintype.card_fin, card_pattern d] using hcard
  exact (lt_of_le_of_lt this hT).false

/-- A pass that reaches every `d`-bit pattern has at least `2 ^ d` steps. -/
lemma min_ticks_cover {d T : Nat}
  (pass : Fin T → Pattern d) (covers : Function.Surjective pass) : 2 ^ d ≤ T := by
  classical
  by_contra h
  exact (no_surj_small T d (lt_of_not_ge h)) ⟨pass, covers⟩

/-- A pass that reaches every 3-bit pattern has at least 8 steps. -/
lemma eight_tick_min {T : Nat}
  (pass : Fin T → Pattern 3) (covers : Function.Surjective pass) : 8 ≤ T := by
  simpa using (min_ticks_cover (d := 3) (T := T) pass covers)

/-! ## One-bit adjacency -/

/-- Two patterns differ in exactly one coordinate (Hamming distance 1). -/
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

/-! ## Gray cycles and Gray covers -/

/-- A Gray cycle on `d` bits: a closed walk of period `2 ^ d` with no repeats
in which consecutive patterns, including the wrap-around pair, differ in
exactly one bit. -/
structure GrayCycle (d : Nat) where
  /-- The walk, indexed by step. -/
  path : Fin (2 ^ d) → Pattern d
  /-- No pattern is visited twice. -/
  inj : Function.Injective path
  /-- Consecutive steps differ in exactly one bit, with wrap-around. -/
  oneBit_step : ∀ i : Fin (2 ^ d), OneBitDiff (path i) (path (i + 1))

/-- A Gray cover with an arbitrary period `T`: a closed one-bit walk that
reaches every pattern. -/
structure GrayCover (d T : Nat) [NeZero T] where
  path : Fin T → Pattern d
  complete : Function.Surjective path
  oneBit_step : ∀ i : Fin T, OneBitDiff (path i) (path (i + 1))

/-- A Gray cover of all `d`-bit patterns has period at least `2 ^ d`. -/
theorem grayCover_min_ticks {d T : Nat} [NeZero T] (w : GrayCover d T) : 2 ^ d ≤ T :=
  min_ticks_cover (d := d) (T := T) w.path w.complete

/-- A Gray cover of all 3-bit patterns has period at least 8. -/
theorem grayCover_eight_tick_min {T : Nat} [NeZero T] (w : GrayCover 3 T) : 8 ≤ T := by
  simpa using (eight_tick_min (T := T) w.path w.complete)

/-! ## The explicit 3-bit cycle -/

/-- The 3-bit pattern with binary code `w`. -/
def pattern3 : Fin 8 → Pattern 3
| ⟨0, _⟩ => fun _ => false
| ⟨1, _⟩ => fun j => decide (j.val = 0)
| ⟨2, _⟩ => fun j => decide (j.val = 1)
| ⟨3, _⟩ => fun j => decide (j.val = 0 ∨ j.val = 1)
| ⟨4, _⟩ => fun j => decide (j.val = 2)
| ⟨5, _⟩ => fun j => decide (j.val = 0 ∨ j.val = 2)
| ⟨6, _⟩ => fun j => decide (j.val = 1 ∨ j.val = 2)
| ⟨7, _⟩ => fun _ => true

/-- The standard 3-bit Gray order as a function `Fin 8 → Fin 8`.

Sequence: [0,1,3,2,6,7,5,4]. -/
def gray8At : Fin 8 → Fin 8
| ⟨0, _⟩ => 0
| ⟨1, _⟩ => 1
| ⟨2, _⟩ => 3
| ⟨3, _⟩ => 2
| ⟨4, _⟩ => 6
| ⟨5, _⟩ => 7
| ⟨6, _⟩ => 5
| ⟨7, _⟩ => 4

/-- The 3-bit Gray-cycle walk (period 8). -/
def grayCycle3Path : Fin 8 → Pattern 3 :=
  fun i => pattern3 (gray8At i)

theorem gray8At_injective : Function.Injective gray8At := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases h <;> rfl

/-- Read a 3-bit pattern back as a number below 8 by binary expansion. -/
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

/-- The walk visits every 3-bit pattern exactly once. -/
theorem grayCycle3_bijective : Function.Bijective grayCycle3Path := by
  classical
  have hFin : Fintype.card (Fin 8) = 8 := by simp
  have hPat' : Fintype.card (Pattern 3) = 2 ^ 3 := card_pattern 3
  have hPow : (2 ^ 3 : Nat) = 8 := by decide
  have hPat : Fintype.card (Pattern 3) = 8 := hPat'.trans hPow
  have hcard : Fintype.card (Fin 8) = Fintype.card (Pattern 3) := hFin.trans hPat.symm
  exact (Fintype.bijective_iff_injective_and_card grayCycle3Path).2 ⟨grayCycle3_injective, hcard⟩

theorem grayCycle3_surjective : Function.Surjective grayCycle3Path :=
  (grayCycle3_bijective).2

/-- Every step of the walk, including the step from the last pattern back to
the first, changes exactly one bit. -/
theorem grayCycle3_oneBit_step : ∀ i : Fin 8, OneBitDiff (grayCycle3Path i) (grayCycle3Path (i + 1)) := by
  intro i
  fin_cases i
  · -- 0 -> 1 (flip bit 0)
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 1 -> 3 (flip bit 1)
    refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 3 -> 2 (flip bit 0)
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 2 -> 6 (flip bit 2)
    refine ⟨⟨2, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 6 -> 7 (flip bit 0)
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 7 -> 5 (flip bit 1)
    refine ⟨⟨1, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 5 -> 4 (flip bit 0)
    refine ⟨⟨0, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢
  · -- 4 -> 0 (wrap-around; flip bit 2)
    refine ⟨⟨2, by decide⟩, ?_, ?_⟩
    · simp [grayCycle3Path, gray8At, pattern3]
    · intro k hk
      fin_cases k <;> simp [grayCycle3Path, gray8At, pattern3] at hk ⊢

/-- The Gray cycle on 3-bit patterns: eight steps, one bit per step, closed. -/
def grayCycle3 : GrayCycle 3 :=
{ path := grayCycle3Path
, inj := grayCycle3_injective
, oneBit_step := grayCycle3_oneBit_step
}

/-- The same walk viewed as a Gray cover of period 8. -/
def grayCover3 : GrayCover 3 8 :=
{ path := grayCycle3Path
, complete := grayCycle3_surjective
, oneBit_step := grayCycle3_oneBit_step
}

/-- Eight is the least period of a closed one-bit walk through all 3-bit
patterns: such a walk exists with period 8, and every such walk has period at
least 8. -/
theorem eight_is_minimal_gray_period :
    Nonempty (GrayCover 3 8) ∧
      ∀ (T : Nat) [NeZero T], Nonempty (GrayCover 3 T) → 8 ≤ T :=
  ⟨⟨grayCover3⟩, fun _ _ h => h.elim fun w => grayCover_eight_tick_min w⟩

end EightTick
end Forcing
end RecognitionPhysics
