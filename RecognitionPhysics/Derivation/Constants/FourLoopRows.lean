import RecognitionPhysics.Constants.FineStructureFourLoopAudit

namespace RecognitionPhysics.Derivation.Constants.FourLoopRows

noncomputable section

open RecognitionPhysics.Constants.FineStructureFourLoopAudit

/-- A closed bound on all three absolute pulls in a single row. -/
def row (x y z n c w o : ℝ) : Prop :=
  |x - c| ≤ n * sigC ∧ |y - w| ≤ n * sigW ∧ |z - o| ≤ n * sigO

theorem row_iff (x y z n c w o : ℝ) :
    row x y z n c w o ↔
      |pull x c sigC| ≤ n ∧ |pull y w sigW| ≤ n ∧ |pull z o sigO| ≤ n := by
  have hc : 0 < sigC := by norm_num [sigC]
  have hw : 0 < sigW := by norm_num [sigW]
  have ho : 0 < sigO := by norm_num [sigO]
  simp only [row, pull, abs_div, abs_of_pos hc, abs_of_pos hw, abs_of_pos ho,
    div_le_iff₀ hc, div_le_iff₀ hw, div_le_iff₀ ho]

/-- For the fourth row the input is a pull at the published reference target.
    Changing that target by d changes the pull by d / sig at fixed input. -/
theorem recenter (x t r sig : ℝ) (hs : 0 < sig) :
    pull x (t - r * sig) sig = r + (x - t) / sig := by
  unfold pull
  field_simp
  ring

def rows (x y z n : ℝ) : Prop :=
  row x y z n (xMR19_c + sh4c) (xMR19_w + sh4w) (xMR19_o + sh4o) ∧
  row x y z n (xM22_c + sh4c) (xM22_w + sh4w) (xM22_o + sh4o) ∧
  row x y z n (xDGG14_c + sh4c) (xDGG14_w + sh4w) (xDGG14_o + sh4o) ∧
  row x y z n (tCol - zSMDR2025_4l_c * sigC) (tWeak - zSMDR2025_4l_w * sigW)
    (tOne - zSMDR2025_4l_o * sigO)

/-- One shared stiffness, one shared conversion strength and fixed wRec. -/
def Fits (K lam n : ℝ) : Prop :=
  rows (lawCol K lam) (lawWeak K lam) (lawOne K) n

def lowW : ℝ := xMR19_w + sh4w
def highW : ℝ := xDGG14_w + sh4w
def lowO : ℝ := xDGG14_o + sh4o
def highO : ℝ := xMR19_o + sh4o

def Bands (y z n : ℝ) : Prop :=
  highW - n * sigW ≤ y ∧ y ≤ lowW + n * sigW ∧
  highO - n * sigO ≤ z ∧ z ≤ lowO + n * sigO

theorem rows_iff (x y z n : ℝ) :
    rows x y z n ↔
    (xDGG14_c + sh4c - n * sigC ≤ x ∧ x ≤ tCol - zSMDR2025_4l_c * sigC + n * sigC) ∧
      Bands y z n := by
  simp only [rows, row, Bands, abs_le, lowW, highW, lowO, highO]
  constructor
  · rintro ⟨⟨_, ⟨_, hy⟩, hz, _⟩, _, ⟨⟨hx2, _⟩, ⟨hy2, _⟩, _, hz2⟩, ⟨_, hx⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨cx, xc⟩, wy, yw, oz, zo⟩
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := target_windows
    unfold xMR19_c xMR19_w xMR19_o xM22_c xM22_w xM22_o xDGG14_c xDGG14_w xDGG14_o
      zSMDR2025_4l_c zSMDR2025_4l_w zSMDR2025_4l_o zSMDR2025_3l_c zSMDR2025_3l_w
      zSMDR2025_3l_o sh4c sh4w sh4o sigC sigW sigO at *
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩,
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> linarith

def coefficient : ℝ := (3 * wRec - 1) / (2 * (1 - wRec))

/-- The conversion cancels because conv 3 = (3/2) conv 2. -/
theorem colour_law (K lam : ℝ) :
    lawCol K lam = 3 / 2 * lawWeak K lam - coefficient * lawOne K := by
  rw [lawCol, lawWeak, lawOne, coefficient, wRec, conv_scale 3]
  ring

theorem colour_automatic {y z n : ℝ} (h : Bands y z n) :
    xDGG14_c + sh4c - n * sigC ≤ 3 / 2 * y - coefficient * z ∧
      3 / 2 * y - coefficient * z ≤ tCol - zSMDR2025_4l_c * sigC + n * sigC := by
  have h5 := target_windows.1
  obtain ⟨h1,h2,h3,h4⟩ := h
  unfold highW lowW highO lowO coefficient wRec xDGG14_c zSMDR2025_4l_c zSMDR2025_3l_c xDGG14_w xMR19_w
    xDGG14_o xMR19_o sh4c sh4w sh4o sigC sigW sigO at *
  constructor <;> linarith

theorem fits_iff (K lam n : ℝ) :
    Fits K lam n ↔ Bands (lawWeak K lam) (lawOne K) n := by
  rw [Fits, rows_iff, colour_law]
  exact ⟨And.right, fun h => ⟨colour_automatic h, h⟩⟩

end

end RecognitionPhysics.Derivation.Constants.FourLoopRows
