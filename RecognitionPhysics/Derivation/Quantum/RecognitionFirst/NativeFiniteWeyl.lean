import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.EightTickWeyl

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl

open scoped BigOperators ComplexConjugate

abbrev Signal (N : ℕ) := ZMod N → ℂ

variable {N : ℕ} [NeZero N]

def shiftBy (a : ZMod N) (f : Signal N) : Signal N := fun k => f (k - a)

def clockBy (b : ZMod N) (f : Signal N) : Signal N :=
  fun k => ZMod.stdAddChar (b * k) * f k

def pairing (f g : Signal N) : ℂ := ∑ k, conj (f k) * g k

theorem character_unit (k : ZMod N) :
    conj (ZMod.stdAddChar k) * ZMod.stdAddChar k = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  simp

theorem character_ne_one {k : ZMod N} (hk : k ≠ 0) : ZMod.stdAddChar k ≠ 1 := by
  intro h
  apply hk
  apply ZMod.injective_stdAddChar
  simpa using h

theorem clock_shift (a b : ZMod N) (f : Signal N) :
    clockBy b (shiftBy a f) =
      ZMod.stdAddChar (b * a) • shiftBy a (clockBy b f) := by
  funext k
  change ZMod.stdAddChar (b * k) * f (k - a) =
    ZMod.stdAddChar (b * a) * (ZMod.stdAddChar (b * (k - a)) * f (k - a))
  have h : b * k = b * a + b * (k - a) := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

theorem shift_clock (a b : ZMod N) (f : Signal N) :
    shiftBy a (clockBy b f) =
      ZMod.stdAddChar (-(b * a)) • clockBy b (shiftBy a f) := by
  funext k
  change ZMod.stdAddChar (b * (k - a)) * f (k - a) =
    ZMod.stdAddChar (-(b * a)) * (ZMod.stdAddChar (b * k) * f (k - a))
  have h : b * (k - a) = -(b * a) + b * k := by ring
  rw [h, AddChar.map_add_eq_mul]
  ring

theorem pairing_smul_right (c : ℂ) (f g : Signal N) :
    pairing f (c • g) = c * pairing f g := by
  unfold pairing
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem clock_pairing (b : ZMod N) (f g : Signal N) :
    pairing (clockBy b f) (clockBy b g) = pairing f g := by
  unfold pairing clockBy
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  calc
    conj (ZMod.stdAddChar (b * k)) * conj (f k) *
        (ZMod.stdAddChar (b * k) * g k) =
      (conj (ZMod.stdAddChar (b * k)) * ZMod.stdAddChar (b * k)) *
        (conj (f k) * g k) := by ring
    _ = conj (f k) * g k := by rw [character_unit, one_mul]

theorem shift_pairing (a : ZMod N) (f g : Signal N) :
    pairing (shiftBy a f) (shiftBy a g) = pairing f g := by
  unfold pairing shiftBy
  exact Fintype.sum_equiv (Equiv.addRight (-a)) _ _
    (by intro k; simp [sub_eq_add_neg])

theorem pairing_zero_of_fixed_braiding
    (U V : Signal N → Signal N) (z : ℂ)
    (hpair : ∀ f g, pairing (U f) (U g) = pairing f g)
    (hbraid : ∀ f, U (V f) = z • V (U f))
    (hz : z ≠ 1) (f : Signal N) (hfixed : U f = f) :
    pairing f (V f) = 0 := by
  have h : pairing f (V f) = z * pairing f (V f) := by
    calc
      pairing f (V f) = pairing (U f) (U (V f)) := (hpair f (V f)).symm
      _ = pairing f (z • V f) := by rw [hfixed, hbraid, hfixed]
      _ = z * pairing f (V f) := pairing_smul_right z f (V f)
  by_contra hn
  apply hz
  apply mul_right_cancel₀ hn
  calc
    z * pairing f (V f) = pairing f (V f) := h.symm
    _ = 1 * pairing f (V f) := (one_mul _).symm

theorem clock_fixed_orthogonal_shift (a b : ZMod N) (f : Signal N)
    (hba : b * a ≠ 0) (hfixed : clockBy b f = f) :
    pairing f (shiftBy a f) = 0 :=
  pairing_zero_of_fixed_braiding (clockBy b) (shiftBy a)
    (ZMod.stdAddChar (b * a)) (clock_pairing b) (clock_shift a b)
    (character_ne_one hba) f hfixed

theorem shift_fixed_orthogonal_clock (a b : ZMod N) (f : Signal N)
    (hba : b * a ≠ 0) (hfixed : shiftBy a f = f) :
    pairing f (clockBy b f) = 0 :=
  pairing_zero_of_fixed_braiding (shiftBy a) (clockBy b)
    (ZMod.stdAddChar (-(b * a))) (shift_pairing a) (shift_clock a b)
    (character_ne_one (neg_ne_zero.mpr hba)) f hfixed

omit [NeZero N] in
theorem shiftBy_add (a b : ZMod N) (f : Signal N) :
    shiftBy a (shiftBy b f) = shiftBy (a + b) f := by
  funext k
  simp only [shiftBy]
  congr 1
  ring

theorem clockBy_add (a b : ZMod N) (f : Signal N) :
    clockBy a (clockBy b f) = clockBy (a + b) f := by
  funext k
  simp only [clockBy, add_mul, AddChar.map_add_eq_mul]
  ring

omit [NeZero N] in
@[simp] theorem shiftBy_zero (f : Signal N) : shiftBy 0 f = f := by
  funext k
  simp [shiftBy]

@[simp] theorem clockBy_zero (f : Signal N) : clockBy 0 f = f := by
  funext k
  simp [clockBy]

omit [NeZero N] in
theorem iterate_shiftBy (a : ZMod N) (n : ℕ) (f : Signal N) :
    ((shiftBy a)^[n]) f = shiftBy (n • a) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, shiftBy_add, succ_nsmul, add_comm]

theorem iterate_clockBy (a : ZMod N) (n : ℕ) (f : Signal N) :
    ((clockBy a)^[n]) f = clockBy (n • a) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, clockBy_add, succ_nsmul, add_comm]

theorem transported_period_fixed {α β : Type*} (J : α → β) (u : α → α) (v : β → β)
    (hJ : Function.Semiconj J u v) (n : ℕ) (hperiod : ∀ x, (u^[n]) x = x) (x : α) :
    (v^[n]) (J x) = J x := by
  calc
    (v^[n]) (J x) = J ((u^[n]) x) := ((hJ.iterate_right n) x).symm
    _ = J x := congrArg J (hperiod x)

omit [NeZero N] in
theorem shift_period (f : Signal N) : ((shiftBy (1 : ZMod N))^[N]) f = f := by
  rw [iterate_shiftBy]
  simp [nsmul_eq_mul]

theorem clock_period (f : Signal N) : ((clockBy (1 : ZMod N))^[N]) f = f := by
  rw [iterate_clockBy]
  simp [nsmul_eq_mul]

theorem exact_refinement_orthogonal {M : ℕ} [NeZero M]
    (r : ZMod M) (hnr : (N : ZMod M) * r ≠ 0) (J : Signal N → Signal M)
    (hS : Function.Semiconj J (shiftBy 1) (shiftBy r))
    (hC : Function.Semiconj J (clockBy 1) (clockBy r)) (f : Signal N) :
    pairing (J f) (shiftBy 1 (J f)) = 0 ∧
      pairing (J f) (clockBy 1 (J f)) = 0 := by
  have hsf := transported_period_fixed J (shiftBy 1) (shiftBy r) hS N shift_period f
  have hcf := transported_period_fixed J (clockBy 1) (clockBy r) hC N clock_period f
  rw [iterate_shiftBy, nsmul_eq_mul] at hsf
  rw [iterate_clockBy, nsmul_eq_mul] at hcf
  constructor
  · exact clock_fixed_orthogonal_shift 1 ((N : ZMod M) * r) (J f)
      (by simpa using hnr) hcf
  · exact shift_fixed_orthogonal_clock ((N : ZMod M) * r) 1 (J f)
      (by simpa using hnr) hsf

theorem character_eight (k : ZMod 8) : ZMod.stdAddChar k = omega ^ k.val := by
  have h1 : ZMod.stdAddChar (1 : ZMod 8) = omega := by
    simpa [omega] using (ZMod.stdAddChar_coe (N := 8) (1 : ℤ))
  calc
    ZMod.stdAddChar k = ZMod.stdAddChar (k.val • (1 : ZMod 8)) := by
      simp [nsmul_eq_mul]
    _ = ZMod.stdAddChar (1 : ZMod 8) ^ k.val := AddChar.map_nsmul_eq_pow _ _ _
    _ = omega ^ k.val := by rw [h1]

theorem shiftBy_one_eight (f : Signal 8) : shiftBy 1 f = shift f := rfl

theorem clockBy_one_eight (f : Signal 8) : clockBy 1 f = clock f := by
  funext k
  simp only [clockBy, one_mul, character_eight, clock]

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
