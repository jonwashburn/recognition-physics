import RecognitionPhysics.Derivation.Constants.FourLoopStrength

namespace RecognitionPhysics.Derivation.Constants.FourLoopPerturbation

noncomputable section

open RecognitionPhysics.Constants.FineStructureFourLoopAudit
open FourLoopRows FourLoopEnvelope FourLoopStrength

abbrev Offset := Fin 4 → Fin 3 → ℝ

def BoundedBy (d : Offset) (r : ℝ) : Prop := ∀ i j, |d i j| ≤ r

def shifted (d : Fin 3 → ℝ) (x y z n c w o : ℝ) : Prop :=
  row x y z n (c + d 0) (w + d 1) (o + d 2)

/-- Independently perturb the twelve reconstructed comparison values, with
    the three denominators and all three response laws unchanged. -/
def FitsOffset (d : Offset) (K lam n : ℝ) : Prop :=
  let x := lawCol K lam
  let y := lawWeak K lam
  let z := lawOne K
  shifted (d 0) x y z n (xMR19_c + sh4c) (xMR19_w + sh4w) (xMR19_o + sh4o) ∧
  shifted (d 1) x y z n (xM22_c + sh4c) (xM22_w + sh4w) (xM22_o + sh4o) ∧
  shifted (d 2) x y z n (xDGG14_c + sh4c) (xDGG14_w + sh4w) (xDGG14_o + sh4o) ∧
  shifted (d 3) x y z n (tCol - zSMDR2025_4l_c * sigC)
    (tWeak - zSMDR2025_4l_w * sigW) (tOne - zSMDR2025_4l_o * sigO)

def allowance (r : ℝ) : ℝ := floorWidth + r / sigW

theorem shift_bound {x a d r s n : ℝ} (hb : |d| ≤ r)
    (hx : |x - a| ≤ floorWidth * s) (hs : sigW ≤ s)
    (hn : allowance r ≤ n) : |x - (a + d)| ≤ n * s := by
  have hp : 0 < sigW := by norm_num [sigW]
  have hr := (abs_nonneg _).trans hb
  have h : floorWidth * s + r ≤ allowance r * s := by
    have he : r = r / sigW * sigW := (div_mul_cancel₀ r (ne_of_gt hp)).symm
    rw [allowance, add_mul]
    exact add_le_add le_rfl (he.le.trans (mul_le_mul_of_nonneg_left hs (div_nonneg hr hp.le)))
  rw [abs_le] at hx hb ⊢
  have h2 := h.trans (mul_le_mul_of_nonneg_right hn (hp.le.trans hs))
  constructor <;> linarith

theorem uniform_bound {K lam r n : ℝ} (hk : Fits K lam floorWidth) (hn : allowance r ≤ n)
    (d : Offset) (hd : BoundedBy d r) : FitsOffset d K lam n := by
  have step (i : Fin 4) {c w o : ℝ}
      (h : row (lawCol K lam) (lawWeak K lam) (lawOne K) floorWidth c w o) :
      shifted (d i) (lawCol K lam) (lawWeak K lam) (lawOne K) n c w o :=
    ⟨shift_bound (hd i 0) h.1 (by norm_num [sigW, sigC]) hn,
     shift_bound (hd i 1) h.2.1 le_rfl hn,
     shift_bound (hd i 2) h.2.2 (by norm_num [sigW, sigO]) hn⟩
  exact ⟨step 0 hk.1, step 1 hk.2.1, step 2 hk.2.2.1, step 3 hk.2.2.2⟩

def opposing (r : ℝ) : Offset :=
  fun i j => if j = 1 then (if i = 0 then -r else if i = 2 then r else 0) else 0

theorem opposing_bounded {r : ℝ} (hr : 0 ≤ r) : BoundedBy (opposing r) r := by
  intro i j
  unfold opposing
  split_ifs <;> simp [abs_of_nonneg hr, hr]

theorem opposing_requires {r K lam n : ℝ} (h : FitsOffset (opposing r) K lam n) :
    allowance r ≤ n := by
  have hl := (abs_le.mp h.2.2.1.2.1).1
  have hu := (abs_le.mp h.1.2.1).2
  change -(n * sigW) ≤ lawWeak K lam - (xDGG14_w + sh4w + r) at hl
  change lawWeak K lam - (xMR19_w + sh4w + -r) ≤ n * sigW at hu
  rw [allowance, floor_value, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by norm_num [sigW] : 0 < sigW)]
  unfold xDGG14_w xMR19_w sh4w sigW at *
  linarith

theorem robust_iff {r : ℝ} (hr : 0 ≤ r) (n : ℝ) :
    (∃ K lam, ∀ d, BoundedBy d r → FitsOffset d K lam n) ↔ allowance r ≤ n := by
  constructor
  · rintro ⟨K, lam, h⟩
    exact opposing_requires (h _ (opposing_bounded hr))
  · intro h
    obtain ⟨K, lam, hk⟩ := shared_minimum.1
    exact ⟨K, lam, uniform_bound hk h⟩

theorem refit_iff {r : ℝ} (hr : 0 ≤ r) (n : ℝ) :
    (∀ d, BoundedBy d r → ∃ K lam, FitsOffset d K lam n) ↔ allowance r ≤ n := by
  constructor
  · intro h
    obtain ⟨K, lam, hk⟩ := h _ (opposing_bounded hr)
    exact opposing_requires hk
  · intro h d hd
    obtain ⟨K, lam, hk⟩ := (robust_iff hr n).mpr h
    exact ⟨K, lam, hk d hd⟩

theorem one_width_margin {r : ℝ} (hr : 0 ≤ r) :
    (∀ d, BoundedBy d r → ∃ K lam, FitsOffset d K lam 1) ↔ r ≤ 0.0000004 := by
  rw [refit_iff hr, allowance, floor_value, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (by norm_num [sigW] : 0 < sigW), sigW]
  constructor <;> intro h <;> linarith

end

end RecognitionPhysics.Derivation.Constants.FourLoopPerturbation
