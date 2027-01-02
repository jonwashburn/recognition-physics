import RecognitionPhysics.Derivation.Foundation.MidpointCalibration

/-! A report on a compact range can be certified by finitely many intervals.
Each interval uses only one rational ratio and its square as report inputs.
The midpoint law and upper bound near balance are separate premises. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open Set

structure Window where
  lo : ℝ
  hi : ℝ
  q : ℚ
  n : ℕ

def widthCoord (g x : ℝ) : ℝ := g * ((x - x⁻¹) / 2)

def logCoord (n : ℕ) (x : ℝ) : ℝ := 2 * (2 ^ n * Real.log x)

def allowance (F : ℝ → ℝ) (g δ M : ℝ) (w : Window) : ℝ :=
  |F w.q - g * Jcost w.q| + 2 * δ +
    (localCeiling F δ M w.q - F w.q) / (2 ^ w.n - 1) +
    (widthCoord g w.hi - widthCoord g w.lo)

def Certified (F : ℝ → ℝ) (g δ ρ M t : ℝ) (w : Window) : Prop :=
  0 < w.lo ∧ (w.q : ℝ) ∈ Icc w.lo w.hi ∧ (1 : ℝ) < 2 ^ w.n ∧
    logCoord w.n w.hi - logCoord w.n w.lo ≤ ρ ∧ allowance F g δ M w ≤ t

theorem cost_width {l u x y g : ℝ} (hg : 0 ≤ g) (hl : 0 < l)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    |g * Jcost x - g * Jcost y| ≤ widthCoord g u - widthCoord g l := by
  have hs (z : ℝ) (hz : z ∈ Icc l u) :
      g * ((l + u⁻¹) / 2 - 1) ≤ g * Jcost z ∧ g * Jcost z ≤ g * ((u + l⁻¹) / 2 - 1) := by
    have hi := inv_anti₀ hl hz.1
    have hj := inv_anti₀ (hl.trans_le hz.1) hz.2
    unfold Jcost
    constructor <;> apply mul_le_mul_of_nonneg_left _ hg <;> linarith [hz.1, hz.2]
  have hh := abs_sub_le_of_le_of_le (hs x hx).1 (hs x hx).2 (hs y hy).1 (hs y hy).2
  unfold widthCoord
  linarith

theorem log_width {l u x y : ℝ} (hl : 0 < l) (n : ℕ)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    2 * (2 ^ n * |Real.log y - Real.log x|) ≤ logCoord n u - logCoord n l := by
  have hs (z : ℝ) (hz : z ∈ Icc l u) : Real.log z ∈ Icc (Real.log l) (Real.log u) :=
    ⟨Real.log_le_log hl hz.1, Real.log_le_log (hl.trans_le hz.1) hz.2⟩
  have hh := abs_sub_le_of_le_of_le (hs y hy).1 (hs y hy).2 (hs x hx).1 (hs x hx).2
  unfold logCoord
  rw [← mul_sub, ← mul_sub]
  gcongr

theorem verified_window {F : ℝ → ℝ} {δ ρ M g t : ℝ} (hg : 0 ≤ g)
    (hm : Midpoint F δ) (hc : Cap F ρ M) {w : Window} (hw : Certified F g δ ρ M t w)
    {x : ℝ} (hx : x ∈ Icc w.lo w.hi) : |F x - g * Jcost x| ≤ t := by
  obtain ⟨hl, hq, hn, hs, ht⟩ := hw
  have hh := local_deviation hm hc (hl.trans_le hq.1) (hl.trans_le hx.1) hn
    ((log_width hl w.n hq hx).trans hs)
  have hd := cost_width hg hl hq hx
  unfold allowance at ht
  have he := abs_le.mp hh
  have ha := abs_le.mp hd
  have hb := abs_le.mp (le_refl |F w.q - g * Jcost w.q|)
  rw [abs_le]
  constructor <;> linarith [he.1, he.2, ha.1, ha.2, hb.1, hb.2]

theorem verified_cover {F : ℝ → ℝ} {δ ρ M g t : ℝ} (hg : 0 ≤ g)
    (hm : Midpoint F δ) (hc : Cap F ρ M) {s : Set ℝ} (W : Finset Window)
    (hW : ∀ w ∈ W, Certified F g δ ρ M t w) (hs : s ⊆ ⋃ w ∈ W, Icc w.lo w.hi) :
    ∀ x ∈ s, |F x - g * Jcost x| ≤ t := by
  intro x hx
  obtain ⟨w, hw, hl⟩ := mem_iUnion₂.mp (hs hx)
  exact verified_window hg hm hc (hW w hw) hl

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
