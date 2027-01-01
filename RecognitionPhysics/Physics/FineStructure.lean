import Mathlib

/-!
# Two numerical evaluations of the inverse fine-structure constant

The formula uses a measured reference inverse coupling of 137.035999177.
For stiffness K = 1.040396 and a count of eight, the cell value is
8K = 8.323168. The two choices of reference cell value differ in how
they treat contributions of equal length. Both are inputs.

The proofs use the slope 0.0794553 directly. The quotient of the rounded
numbers 10.888 and 137.036 is about 0.07945357. The proof does not
identify that quotient with the supplied slope.

The two reference cell values are 8.32381334 plus 0.00026390 or
0.00067978. Their supplied errors are 0.0005744 and 0.0005766.
Only those two cell errors enter the uncertainty calculation. The
proofs evaluate the linear model for a fixed stiffness, slope and
reference inverse coupling. An independent prediction would also
require a derivation of the inputs and a choice of matching rule.
-/

namespace RecognitionPhysics.Physics.FineStructure

noncomputable section

def lightCount : ℕ := 8

def lightAtCell (K : ℝ) : ℝ := (lightCount : ℝ) * K

def longWaveV11 : ℝ := 1040396 / 1000000

def alphaInvMeasured : ℝ := 137035999177 / 1000000000

def carrySlope : ℝ := 794553 / 10000000

def alphaInvAtRest (x ask : ℝ) : ℝ := alphaInvMeasured + (x - ask) / carrySlope

def photonAskV192First : ℝ := 832407724 / 100000000
def photonSigmaV192First : ℝ := 5744 / 10000000
def photonAskV192Second : ℝ := 832449312 / 100000000
def photonSigmaV192Second : ℝ := 5766 / 10000000

/-- For a cell reference A, evaluate 137.035999177 + (8K - A) / 0.0794553.
The first value lies in (137.02455, 137.02465), the second in
(137.01925, 137.01935). The half-width 0.00005 bounds rounding alone. -/
theorem alphaInv_from_record_v192 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV192First - 1370246 / 10000| < 1 / 20000 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV192Second - 1370193 / 10000| < 1 / 20000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV192First photonAskV192Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV192First : ℝ := photonSigmaV192First / carrySlope
def alphaInvSigmaV192Second : ℝ := photonSigmaV192Second / carrySlope

/-- Dividing the two quoted cell errors by 0.0794553 puts the respective
errors in (0.00715, 0.00725) and (0.00725, 0.00735). These propagated
errors differ from the rounding intervals above. -/
theorem alphaInvSigmaV192_values :
    |alphaInvSigmaV192First - 72 / 10000| < 1 / 20000 ∧ |alphaInvSigmaV192Second - 73 / 10000| < 1 / 20000 := by
  unfold alphaInvSigmaV192First alphaInvSigmaV192Second photonSigmaV192First photonSigmaV192Second carrySlope
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- The residual is the measured central value minus the calculated value.
In units of the corresponding unrounded propagated error it lies in
(1.575, 1.585) for the first alternative and (2.295, 2.305) for the second.
Both calculations fall below the measurement. -/
theorem measured_above_both_v192 :
    (63 / 40 * alphaInvSigmaV192First <
        alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV192First ∧
      alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV192First < 317 / 200 * alphaInvSigmaV192First) ∧
    (459 / 200 * alphaInvSigmaV192Second <
        alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV192Second ∧
      alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV192Second < 461 / 200 * alphaInvSigmaV192Second) := by
  unfold alphaInvAtRest alphaInvSigmaV192First alphaInvSigmaV192Second alphaInvMeasured carrySlope lightAtCell lightCount
    longWaveV11 photonAskV192First photonAskV192Second photonSigmaV192First photonSigmaV192Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

end

end RecognitionPhysics.Physics.FineStructure
