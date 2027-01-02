import RecognitionPhysics.Derivation.Economics.ConsumptionCapacity

/-!
# How a stock reading is calibrated

A positive reading depends only on feasible consumptions. One additional
consumption adds a fixed positive increment. When the capacity is exactly
the requirement, the reading is one. These conditions force a family with
a positive intercept. They leave one scale undetermined. The increment is
constant for a given participant, not universal across participants.
-/

namespace RecognitionPhysics.Derivation.Economics.StockCalibration

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ConsumptionCapacity

noncomputable section

/-- A stock with exactly n ready units on each side witnesses each capacity. -/
def sample (n : ℕ) : PhysicalState :=
  ⟨⟨0,n,0,0,0,0⟩, ⟨0,n,0,0,0,0⟩⟩

theorem at_sample (i : Person) (n : ℕ) : amount (sample n) i = n := by
  simp [amount, PhysicalState.stock, sample, Stock.available]

structure Calibrated (i : Person) (d : ℕ) (f : PhysicalState → ℝ) (u : ℝ) : Prop where
  pos : ∀ s, 0 < f s
  unit_pos : 0 < u
  respects : ∀ s t, (∀ n, CanTake s i n ↔ CanTake t i n) → f s = f t
  extra : ∀ s t, amount t i = amount s i + 1 → f t = f s + u
  neutral : ∀ s, amount s i = d → f s = 1

def ratio (b : ℝ) (d n : ℕ) : ℝ := (b + n) / (b + d)

def signal (i : Person) (d : ℕ) (b : ℝ) (s : PhysicalState) : ℝ :=
  ratio b d (amount s i)

variable {i : Person} {d : ℕ} {b u : ℝ} {f : PhysicalState → ℝ}

theorem affine (h : Calibrated i d f u) (s : PhysicalState) :
    f s = f (sample 0) + amount s i * u := by
  have ha : ∀ n : ℕ, f (sample n) = f (sample 0) + n * u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [h.extra (sample n) (sample (n + 1)) (by simp only [at_sample]), ih]
        push_cast
        ring
  rw [h.respects s (sample (amount s i)) (same_options.mpr (at_sample i _).symm)]
  exact ha _

theorem canonical (h : Calibrated i d f u) :
    ∃ b : ℝ, 0 < b ∧ u = 1 / (b + d) ∧ f = signal i d b := by
  have hu := h.unit_pos
  have hp := h.pos (sample 0)
  have hn := affine h (sample d)
  rw [at_sample, h.neutral _ (at_sample _ _)] at hn
  let b := f (sample 0) / u
  have hb : 0 < b := div_pos hp hu
  have hb' : b * u = f (sample 0) := div_mul_cancel₀ _ hu.ne'
  have hd : 0 < b + d := by positivity
  have he : u * (b + d) = 1 := by nlinarith
  refine ⟨b,hb,(eq_div_iff hd.ne').mpr he,?_⟩
  funext s
  rw [affine h, signal, ratio]
  apply (eq_div_iff hd.ne').mpr
  rw [← hb', ← add_mul, mul_assoc, he, mul_one]

theorem allowed (i : Person) (d : ℕ) (hb : 0 < b) :
    Calibrated i d (signal i d b) (1 / (b + d)) := by
  have hd : 0 < b + d := by positivity
  constructor
  · intro s
    unfold signal ratio
    positivity
  · positivity
  · intro s t h
    simp only [signal,same_options.mp h]
  · intro s t h
    rw [signal,signal,ratio,ratio,h,Nat.cast_add,Nat.cast_one,← add_div,add_assoc]
  · intro s hs
    rw [signal,ratio,hs,div_self hd.ne']

theorem recover_offset {n : ℕ} (hn : n ≠ d) (hb : 0 < b) :
    (n - (d : ℝ) * ratio b d n) / (ratio b d n - 1) = b := by
  have hd : 0 < b + d := by positivity
  have hn' : (n : ℝ) ≠ d := by exact_mod_cast hn
  have he : ratio b d n ≠ 1 := by
    rw [ratio, Ne, div_eq_one_iff_eq hd.ne']
    exact fun h => hn' (add_left_cancel h)
  apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
  unfold ratio
  field_simp
  ring

theorem distinct_readings {c : ℝ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    {s : PhysicalState} (hs : amount s i ≠ d) :
    signal i d b s ≠ signal i d c s := by
  intro h
  have r := recover_offset hs hb
  unfold signal at h
  rw [h, recover_offset hs hc] at r
  exact hne r.symm

end

end RecognitionPhysics.Derivation.Economics.StockCalibration
