import Mathlib

namespace RecognitionPhysics.Constants.FineStructureOnTheRecord

noncomputable section

def cellEdge : ℝ := 2 * Real.sqrt (Real.log 2)

theorem cellEdge_bounds : 1.6651 < cellEdge ∧ cellEdge < 1.6652 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hpos : (0 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) h1)
  constructor
  · have : (0.83255 : ℝ) < Real.sqrt (Real.log 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    unfold cellEdge
    linarith
  · have : Real.sqrt (Real.log 2) < (0.8326 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    unfold cellEdge
    linarith

def lightCount : ℕ := 8

def colourCount : ℕ := 4

theorem light_is_twice_colour : lightCount = 2 * colourCount := rfl

def meanLoopWeight : ℝ := 1040851 / 1000000

def ownStiffness : ℝ := 1040747 / 1000000

def longWaveFirstOrder : ℝ := 1040851 / 1000000 - 472580 / 1000000000

def longWave : ℝ := 1040399 / 1000000

theorem longWave_orders_agree : |longWave - longWaveFirstOrder| < 22 / 1000000 := by
  unfold longWave longWaveFirstOrder
  rw [abs_lt]
  constructor <;> norm_num

theorem reads_ordered : longWave < ownStiffness ∧ ownStiffness < meanLoopWeight := by
  unfold longWave ownStiffness meanLoopWeight
  constructor <;> norm_num

def lightAtCell (K : ℝ) : ℝ := (lightCount : ℝ) * K

def colourAtCell (K : ℝ) : ℝ := (colourCount : ℝ) * K

def stay : ℝ := 4 * meanLoopWeight / (meanLoopWeight + 3)

def weakShare (D : ℝ) : ℝ := (8 - D) / (18 - 3 * D)

def photonAsk : ℝ := 83238178 / 10000000

def photonSigma : ℝ := 8109 / 10000000

def colourAsk : ℝ := 41635776 / 10000000

def colourSigma : ℝ := 4976 / 1000000

def shareAsk : ℝ := 4674948 / 10000000

def shareSigma : ℝ := 56 / 1000000

theorem light_closes : |lightAtCell longWave - photonAsk| < photonSigma := by
  unfold lightAtCell lightCount longWave photonAsk photonSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem light_closes_first_order : |lightAtCell longWaveFirstOrder - photonAsk| < photonSigma := by
  unfold lightAtCell lightCount longWaveFirstOrder photonAsk photonSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem colour_closes : |colourAtCell longWave - colourAsk| < colourSigma := by
  unfold colourAtCell colourCount longWave colourAsk colourSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem share_closes : |weakShare stay - shareAsk| < shareSigma := by
  unfold weakShare stay meanLoopWeight shareAsk shareSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem package_closes_three :
    |lightAtCell longWave - photonAsk| < photonSigma ∧
    |colourAtCell longWave - colourAsk| < colourSigma ∧
    |weakShare stay - shareAsk| < shareSigma :=
  ⟨light_closes, colour_closes, share_closes⟩

theorem ownStiffness_misses_light : 2 * photonSigma < lightAtCell ownStiffness - photonAsk := by
  unfold lightAtCell lightCount ownStiffness photonAsk photonSigma
  norm_num

theorem mean_misses_light : 3 * photonSigma < lightAtCell meanLoopWeight - photonAsk := by
  unfold lightAtCell lightCount meanLoopWeight photonAsk photonSigma
  norm_num

def scaleDressing : ℝ := 104108125 / 100000000

theorem scaleDressing_misses : 5 * photonSigma < lightAtCell scaleDressing - photonAsk := by
  unfold lightAtCell lightCount scaleDressing photonAsk photonSigma
  norm_num

def alphaInvMeasured : ℝ := 137035999177 / 1000000000

def carrySlope : ℝ := 794553 / 10000000

def alphaInvAtRest (x ask : ℝ) : ℝ := alphaInvMeasured + (x - ask) / carrySlope

theorem alphaInv_from_record :
    |alphaInvAtRest (lightAtCell longWave) photonAsk - 1370281 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWave photonAsk
  rw [abs_lt]
  constructor <;> norm_num

def alphaInvSigma : ℝ := photonSigma / carrySlope

theorem alphaInvSigma_value : |alphaInvSigma - 102 / 10000| < 1 / 10000 := by
  unfold alphaInvSigma photonSigma carrySlope
  rw [abs_lt]
  constructor <;> norm_num

theorem alphaInv_within_one_error :
    |alphaInvAtRest (lightAtCell longWave) photonAsk - alphaInvMeasured| < alphaInvSigma := by
  unfold alphaInvAtRest alphaInvSigma alphaInvMeasured carrySlope lightAtCell lightCount longWave photonAsk photonSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem alphaInv_relative :
    |alphaInvAtRest (lightAtCell longWave) photonAsk - alphaInvMeasured| < alphaInvMeasured / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWave photonAsk
  rw [abs_lt]
  constructor <;> norm_num

def photonAskData : ℝ := 83262248 / 10000000

def photonSigmaData : ℝ := 12489 / 10000000

def shareAskData : ℝ := 4673305 / 10000000

def shareSigmaData : ℝ := 86 / 1000000

theorem longWave_misses_on_data : 2 * photonSigmaData < photonAskData - lightAtCell longWave := by
  unfold photonAskData photonSigmaData lightAtCell lightCount longWave
  norm_num

theorem share_strained_on_data : shareSigmaData < weakShare stay - shareAskData := by
  unfold weakShare stay meanLoopWeight shareAskData shareSigmaData
  norm_num

def photonAskRecordInputs : ℝ := 8323711 / 1000000

def strongCouplingFromColour : ℝ := 118354 / 1000000

theorem light_closes_record_inputs : |lightAtCell longWave - photonAskRecordInputs| < photonSigma := by
  unfold lightAtCell lightCount longWave photonAskRecordInputs photonSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem alphaInv_from_record_inputs :
    |alphaInvAtRest (lightAtCell longWave) photonAskRecordInputs - 1370295 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWave photonAskRecordInputs
  rw [abs_lt]
  constructor <;> norm_num

def hadronicAsked : ℝ := 278785 / 10000000

def hadronicAskedSigma : ℝ := 561 / 10000000

def hadronicLattice : ℝ := 27821 / 1000000

def hadronicLatticeSigma : ℝ := 49 / 1000000

def hadronicData : ℝ := 27600 / 1000000

def hadronicDataSigma : ℝ := 100 / 1000000

theorem lattice_within_one :
    (hadronicAsked - hadronicLattice) ^ 2 < hadronicAskedSigma ^ 2 + hadronicLatticeSigma ^ 2 := by
  unfold hadronicAsked hadronicLattice hadronicAskedSigma hadronicLatticeSigma
  norm_num

theorem data_beyond_two :
    4 * (hadronicAskedSigma ^ 2 + hadronicDataSigma ^ 2) < (hadronicAsked - hadronicData) ^ 2 := by
  unfold hadronicAsked hadronicData hadronicAskedSigma hadronicDataSigma
  norm_num

def hadronicPion2023 : ℝ := 27707 / 1000000

def hadronicPion2023Sigma : ℝ := 45 / 1000000

theorem pion2023_strains :
    4 * (hadronicAskedSigma ^ 2 + hadronicPion2023Sigma ^ 2) < (hadronicAsked - hadronicPion2023) ^ 2 ∧
    (hadronicAsked - hadronicPion2023) ^ 2 < 9 * (hadronicAskedSigma ^ 2 + hadronicPion2023Sigma ^ 2) := by
  unfold hadronicAsked hadronicPion2023 hadronicAskedSigma hadronicPion2023Sigma
  constructor <;> norm_num

theorem asked_above_named_determinations :
    hadronicLattice < hadronicAsked ∧ hadronicData < hadronicAsked ∧ hadronicPion2023 < hadronicAsked := by
  unfold hadronicLattice hadronicData hadronicPion2023 hadronicAsked
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

def threeAsksK : ℝ := 1040243 / 1000000

def threeAsksKSigma : ℝ := 241 / 1000000

def lightAsksK : ℝ := photonAsk / 8

theorem three_closes_on_longWave : |longWave - threeAsksK| < threeAsksKSigma := by
  unfold longWave threeAsksK threeAsksKSigma
  rw [abs_lt]
  constructor <;> norm_num

theorem longWave_between_asks : threeAsksK < longWave ∧ longWave < lightAsksK := by
  unfold threeAsksK longWave lightAsksK photonAsk
  constructor <;> norm_num

theorem asks_agree :
    (lightAsksK - threeAsksK) ^ 2 < threeAsksKSigma ^ 2 + (photonSigma / 8) ^ 2 := by
  unfold lightAsksK threeAsksK threeAsksKSigma photonAsk photonSigma
  norm_num

def LightAtCellReading (lightStiffnessAtCell : ℝ) : Prop :=
  lightStiffnessAtCell = (lightCount : ℝ) * longWave

theorem closes_of_reading (x : ℝ) (h : LightAtCellReading x) :
    |x - photonAsk| < photonSigma ∧ |alphaInvAtRest x photonAsk - alphaInvMeasured| < alphaInvSigma := by
  have hx : x = lightAtCell longWave := h
  subst hx
  exact ⟨light_closes, alphaInv_within_one_error⟩

def longWaveV11 : ℝ := 1040396 / 1000000

def meanLoopWeightV11 : ℝ := 10408495 / 10000000
def ownStiffnessV11 : ℝ := 1040760 / 1000000

def photonAskV11 : ℝ := 83238271 / 10000000
def photonSigmaV11 : ℝ := 5727 / 10000000

def colourAskV11 : ℝ := 41635846 / 10000000
def colourSigmaV11 : ℝ := 4975 / 1000000
def shareAskV11 : ℝ := 4674982 / 10000000
def shareSigmaV11 : ℝ := 583 / 10000000

theorem light_within_two_v11 :
    photonSigmaV11 < |lightAtCell longWaveV11 - photonAskV11| ∧
      |lightAtCell longWaveV11 - photonAskV11| < 2 * photonSigmaV11 := by
  unfold lightAtCell lightCount longWaveV11 photonAskV11 photonSigmaV11
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem colour_closes_v11 : |colourAtCell longWaveV11 - colourAskV11| < colourSigmaV11 := by
  unfold colourAtCell colourCount longWaveV11 colourAskV11 colourSigmaV11
  rw [abs_lt]; constructor <;> norm_num

theorem share_closes_v11 : |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV11| < shareSigmaV11 := by
  unfold weakShare meanLoopWeightV11 shareAskV11 shareSigmaV11
  rw [abs_lt]; constructor <;> norm_num

theorem package_within_two_v11 :
    |lightAtCell longWaveV11 - photonAskV11| < 2 * photonSigmaV11 ∧
    |colourAtCell longWaveV11 - colourAskV11| < 2 * colourSigmaV11 ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV11| < 2 * shareSigmaV11 :=
  ⟨light_within_two_v11.2, lt_trans colour_closes_v11 (by unfold colourSigmaV11; norm_num),
    lt_trans share_closes_v11 (by unfold shareSigmaV11; norm_num)⟩

theorem alphaInv_from_record_v11 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV11 - 1370277 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV11
  rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV11 : ℝ := photonSigmaV11 / carrySlope

theorem alphaInvSigmaV11_value : |alphaInvSigmaV11 - 72 / 10000| < 1 / 10000 := by
  unfold alphaInvSigmaV11 photonSigmaV11 carrySlope
  rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_within_two_v11 :
    alphaInvSigmaV11 < |alphaInvAtRest (lightAtCell longWaveV11) photonAskV11 - alphaInvMeasured| ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV11 - alphaInvMeasured| < 2 * alphaInvSigmaV11 := by
  unfold alphaInvAtRest alphaInvSigmaV11 alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV11
    photonSigmaV11
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

def photonAskLedgerV11 : ℝ := 83237197 / 10000000
def photonSigmaLedgerV11 : ℝ := 5408 / 10000000

theorem alphaInv_ledger_inputs_v11 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskLedgerV11 - 1370291 / 10000| < 1 / 10000 ∧
      |lightAtCell longWaveV11 - photonAskLedgerV11| < 2 * photonSigmaLedgerV11 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskLedgerV11
    photonSigmaLedgerV11
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem reads_miss_light_v11 :
    3 * photonSigmaV11 < lightAtCell ownStiffnessV11 - photonAskV11 ∧
      5 * photonSigmaV11 < lightAtCell meanLoopWeightV11 - photonAskV11 := by
  unfold lightAtCell lightCount ownStiffnessV11 meanLoopWeightV11 photonAskV11 photonSigmaV11
  constructor <;> norm_num

def photonAskDataV11 : ℝ := 83262341 / 10000000
def photonSigmaDataV11 : ℝ := 1108 / 1000000

theorem misses_on_data_v11 :
    2 * photonSigmaDataV11 < photonAskDataV11 - lightAtCell longWaveV11 ∧
      photonAskDataV11 - lightAtCell longWaveV11 < 3 * photonSigmaDataV11 := by
  unfold photonAskDataV11 photonSigmaDataV11 lightAtCell lightCount longWaveV11
  constructor <;> norm_num

def hadronicAskedV11 : ℝ := 278815 / 10000000
def hadronicAskedV11Sigma : ℝ := 191 / 10000000
def hadronicAskedLedgerV11 : ℝ := 278717 / 10000000
def hadronicAskedLedgerV11Sigma : ℝ := 82 / 10000000

theorem fails_below_v11 (h : ℝ) (hh : h < 27576 / 1000000) :
    9 * (hadronicAskedV11Sigma ^ 2 + (1 / 10000) ^ 2) < (hadronicAskedV11 - h) ^ 2 := by
  unfold hadronicAskedV11 hadronicAskedV11Sigma
  have : (3055 : ℝ) / 10000000 < 278815 / 10000000 - h := by linarith
  have h0 : (0 : ℝ) ≤ 3055 / 10000000 := by norm_num
  nlinarith

theorem fails_below_v11_5e5 (h : ℝ) (hh : h < 27720 / 1000000) :
    9 * (hadronicAskedV11Sigma ^ 2 + (5 / 100000) ^ 2) < (hadronicAskedV11 - h) ^ 2 := by
  unfold hadronicAskedV11 hadronicAskedV11Sigma
  have : (1615 : ℝ) / 10000000 < 278815 / 10000000 - h := by linarith
  have h0 : (0 : ℝ) ≤ 1615 / 10000000 := by norm_num
  nlinarith

def hadronicErlerKuberski2024 : ℝ := 2794 / 100000
def hadronicErlerKuberski2024Sigma : ℝ := 9 / 100000

theorem not_above_every_determination :
    hadronicAsked < hadronicErlerKuberski2024 ∧ hadronicAskedV11 < hadronicErlerKuberski2024 ∧
      (hadronicErlerKuberski2024 - hadronicAsked) ^ 2 ≤ 4 * (hadronicAskedSigma ^ 2 + hadronicErlerKuberski2024Sigma ^ 2) ∧
      (hadronicErlerKuberski2024 - hadronicAskedV11) ^ 2 ≤
        4 * (hadronicAskedV11Sigma ^ 2 + hadronicErlerKuberski2024Sigma ^ 2) := by
  unfold hadronicAsked hadronicAskedV11 hadronicErlerKuberski2024 hadronicAskedSigma hadronicAskedV11Sigma
    hadronicErlerKuberski2024Sigma
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

def threeAsksKV11 : ℝ := 1040244 / 1000000

theorem three_closes_on_longWaveV11 : |longWaveV11 - threeAsksKV11| < threeAsksKSigma := by
  unfold longWaveV11 threeAsksKV11 threeAsksKSigma
  rw [abs_lt]; constructor <;> norm_num

def LightAtCellReadingV11 (lightStiffnessAtCell : ℝ) : Prop :=
  lightStiffnessAtCell = (lightCount : ℝ) * longWaveV11

theorem closes_of_reading_v11 (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV11| < 2 * photonSigmaV11 ∧
      |alphaInvAtRest x photonAskV11 - alphaInvMeasured| < 2 * alphaInvSigmaV11 := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  exact ⟨light_within_two_v11.2, alphaInv_within_two_v11.2⟩

def photonAskV12 : ℝ := 83238133 / 10000000

def ownStiffnessV12 : ℝ := 1040759 / 1000000

theorem light_within_two_v12 :
    photonSigmaV11 < |lightAtCell longWaveV11 - photonAskV12| ∧
      |lightAtCell longWaveV11 - photonAskV12| < 2 * photonSigmaV11 := by
  unfold lightAtCell lightCount longWaveV11 photonAskV12 photonSigmaV11
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem package_within_two_v12 :
    |lightAtCell longWaveV11 - photonAskV12| < 2 * photonSigmaV11 ∧
    |colourAtCell longWaveV11 - colourAskV11| < 2 * colourSigmaV11 ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV11| < 2 * shareSigmaV11 :=
  ⟨light_within_two_v12.2, package_within_two_v11.2.1, package_within_two_v11.2.2⟩

theorem alphaInv_from_record_v12 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV12 - 1370279 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV12
  rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_within_two_v12 :
    alphaInvSigmaV11 < |alphaInvAtRest (lightAtCell longWaveV11) photonAskV12 - alphaInvMeasured| ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV12 - alphaInvMeasured| < 2 * alphaInvSigmaV11 := by
  unfold alphaInvAtRest alphaInvSigmaV11 alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV12
    photonSigmaV11
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

def photonAskLedgerV12 : ℝ := 83237059 / 10000000

theorem alphaInv_ledger_inputs_v12 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskLedgerV12 - 1370292 / 10000| < 1 / 10000 ∧
      |lightAtCell longWaveV11 - photonAskLedgerV12| < photonSigmaLedgerV11 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskLedgerV12
    photonSigmaLedgerV11
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem reads_miss_light_v12 :
    3 * photonSigmaV11 < lightAtCell ownStiffnessV12 - photonAskV12 ∧
      5 * photonSigmaV11 < lightAtCell meanLoopWeightV11 - photonAskV12 := by
  unfold lightAtCell lightCount ownStiffnessV12 meanLoopWeightV11 photonAskV12 photonSigmaV11
  constructor <;> norm_num

def photonAskDataV12 : ℝ := 83262203 / 10000000

theorem misses_on_data_v12 :
    2 * photonSigmaDataV11 < photonAskDataV12 - lightAtCell longWaveV11 ∧
      photonAskDataV12 - lightAtCell longWaveV11 < 3 * photonSigmaDataV11 := by
  unfold photonAskDataV12 photonSigmaDataV11 lightAtCell lightCount longWaveV11
  constructor <;> norm_num

def hadronicAskedV12 : ℝ := 278803 / 10000000
def hadronicAskedLedgerV12 : ℝ := 278704 / 10000000

theorem v12_ask_beside_filing : |hadronicAskedV12 - hadronicAskedV11| < hadronicAskedV11Sigma / 10 := by
  unfold hadronicAskedV12 hadronicAskedV11 hadronicAskedV11Sigma
  rw [abs_lt]; constructor <;> norm_num

theorem fails_below_v12 (h : ℝ) (hh : h < 27574 / 1000000) :
    9 * (hadronicAskedV11Sigma ^ 2 + (1 / 10000) ^ 2) < (hadronicAskedV12 - h) ^ 2 := by
  unfold hadronicAskedV12 hadronicAskedV11Sigma
  have : (3063 : ℝ) / 10000000 < 278803 / 10000000 - h := by linarith
  have h0 : (0 : ℝ) ≤ 3063 / 10000000 := by norm_num
  nlinarith

theorem not_above_every_determination_v12 :
    hadronicAskedV12 < hadronicErlerKuberski2024 ∧
      (hadronicErlerKuberski2024 - hadronicAskedV12) ^ 2 ≤
        4 * (hadronicAskedV11Sigma ^ 2 + hadronicErlerKuberski2024Sigma ^ 2) := by
  unfold hadronicAskedV12 hadronicErlerKuberski2024 hadronicAskedV11Sigma hadronicErlerKuberski2024Sigma
  constructor <;> norm_num

theorem closes_of_reading_v12 (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV12| < 2 * photonSigmaV11 ∧
      |alphaInvAtRest x photonAskV12 - alphaInvMeasured| < 2 * alphaInvSigmaV11 := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  exact ⟨light_within_two_v12.2, alphaInv_within_two_v12.2⟩

def photonAskV17 : ℝ := 8324167 / 1000000

def photonSigmaV17 : ℝ := 852 / 1000000

def colourAskV17 : ℝ := 4163743 / 1000000
def colourSigmaV17 : ℝ := 5105 / 1000000

def shareAskV17 : ℝ := 4674974 / 10000000
def shareSigmaV17 : ℝ := 709 / 10000000

def matchingComputedC : ℝ := -36536 / 100000

def lightMatchingLineV17 : ℝ := 631 / 1000000

theorem photonAskV17_is_first_order_plus_computed :
    |photonAskV17 - (photonAskV12 + 354 / 1000000)| < 1 / 1000000 := by
  unfold photonAskV17 photonAskV12
  rw [abs_lt]; constructor <;> norm_num

theorem photonSigmaV17_is_quadrature :
    |photonSigmaV17 ^ 2 - (photonSigmaV11 ^ 2 + lightMatchingLineV17 ^ 2)| < 1 / 1000000000 := by
  unfold photonSigmaV17 photonSigmaV11 lightMatchingLineV17
  rw [abs_lt]; constructor <;> norm_num

theorem light_within_two_v17 :
    photonSigmaV17 < |lightAtCell longWaveV11 - photonAskV17| ∧
      |lightAtCell longWaveV11 - photonAskV17| < 2 * photonSigmaV17 := by
  unfold lightAtCell lightCount longWaveV11 photonAskV17 photonSigmaV17
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem colour_closes_v17 : |colourAtCell longWaveV11 - colourAskV17| < colourSigmaV17 := by
  unfold colourAtCell colourCount longWaveV11 colourAskV17 colourSigmaV17
  rw [abs_lt]; constructor <;> norm_num

theorem share_closes_v17 :
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV17| < shareSigmaV17 := by
  unfold weakShare meanLoopWeightV11 shareAskV17 shareSigmaV17
  rw [abs_lt]; constructor <;> norm_num

theorem package_within_two_v17 :
    |lightAtCell longWaveV11 - photonAskV17| < 2 * photonSigmaV17 ∧
    |colourAtCell longWaveV11 - colourAskV17| < 2 * colourSigmaV17 ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV17| < 2 * shareSigmaV17 :=
  ⟨light_within_two_v17.2, lt_trans colour_closes_v17 (by unfold colourSigmaV17; norm_num),
    lt_trans share_closes_v17 (by unfold shareSigmaV17; norm_num)⟩

theorem alphaInv_from_record_v17 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV17 - 1370234 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV17
  rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV17 : ℝ := photonSigmaV17 / carrySlope

theorem alphaInvSigmaV17_value : |alphaInvSigmaV17 - 107 / 10000| < 1 / 10000 := by
  unfold alphaInvSigmaV17 photonSigmaV17 carrySlope
  rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_within_two_v17 :
    alphaInvSigmaV17 < |alphaInvAtRest (lightAtCell longWaveV11) photonAskV17 - alphaInvMeasured| ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV17 - alphaInvMeasured| < 2 * alphaInvSigmaV17 := by
  unfold alphaInvAtRest alphaInvSigmaV17 alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV17
    photonSigmaV17
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem alphaInv_earlier_dressing_v17 :
    |alphaInvAtRest (lightAtCell longWave) photonAskV17 - 1370237 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWave photonAskV17
  rw [abs_lt]; constructor <;> norm_num

def photonAskLedgerV17 : ℝ := 8324060 / 1000000
def photonSigmaLedgerV17 : ℝ := 831 / 1000000

theorem alphaInv_ledger_inputs_v17 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskLedgerV17 - 1370248 / 10000| < 1 / 10000 ∧
      photonSigmaLedgerV17 < |lightAtCell longWaveV11 - photonAskLedgerV17| ∧
      |lightAtCell longWaveV11 - photonAskLedgerV17| < 2 * photonSigmaLedgerV17 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskLedgerV17
    photonSigmaLedgerV17
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num [abs_of_neg, abs_of_pos]
  · norm_num [abs_of_neg, abs_of_pos]

def hadronicAskedV17 : ℝ := 27913 / 1000000
def hadronicAskedV17Sigma : ℝ := 61 / 1000000
def hadronicAskedLedgerV17 : ℝ := 27903 / 1000000
def hadronicAskedLedgerV17Sigma : ℝ := 59 / 1000000

theorem hadronicAskedV17_is_shift :
    |hadronicAskedV17 - (hadronicAskedV12 + (354 / 1000000) / (10888 / 1000))| < 1 / 1000000 := by
  unfold hadronicAskedV17 hadronicAskedV12
  rw [abs_lt]; constructor <;> norm_num

theorem lattice_moved_conditional_v17 :
    |lightAtCell longWaveV11 - (photonAskV17 - 7 / 100000 * (10888 / 1000))| < 3 / 10 * photonSigmaV17 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) (photonAskV17 - 7 / 100000 * (10888 / 1000)) - 1370330 / 10000| <
        1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV17 photonSigmaV17
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem closes_of_reading_v17 (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV17| < 2 * photonSigmaV17 ∧
      |alphaInvAtRest x photonAskV17 - alphaInvMeasured| < 2 * alphaInvSigmaV17 := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  exact ⟨light_within_two_v17.2, alphaInv_within_two_v17.2⟩

def photonAskV18 : ℝ := 8324451 / 1000000
def photonSigmaV18 : ℝ := 750 / 1000000

def colourAskV18 : ℝ := 4164320 / 1000000
def colourSigmaV18 : ℝ := 5078 / 1000000

def shareAskV18 : ℝ := 4675136 / 10000000
def shareSigmaV18 : ℝ := 661 / 10000000

def lightComputedSinceV17 : ℝ := 2832 / 10000000

def lightTopScalarLineV18 : ℝ := 255 / 10000000
def lightJumpLineV18 : ℝ := 4844 / 10000000

theorem photonAskV18_is_v17_plus_computed :
    |photonAskV18 - (photonAskV17 + lightComputedSinceV17)| < 1 / 1000000 := by
  unfold photonAskV18 photonAskV17 lightComputedSinceV17
  rw [abs_lt]; constructor <;> norm_num

theorem photonSigmaV18_is_quadrature :
    |photonSigmaV18 ^ 2 - (photonSigmaV11 ^ 2 + lightTopScalarLineV18 ^ 2 + lightJumpLineV18 ^ 2)| < 1 / 1000000000 := by
  unfold photonSigmaV18 photonSigmaV11 lightTopScalarLineV18 lightJumpLineV18
  rw [abs_lt]; constructor <;> norm_num

theorem light_within_two_v18 :
    photonSigmaV18 < |lightAtCell longWaveV11 - photonAskV18| ∧
      |lightAtCell longWaveV11 - photonAskV18| < 2 * photonSigmaV18 := by
  unfold lightAtCell lightCount longWaveV11 photonAskV18 photonSigmaV18
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem colour_closes_v18 : |colourAtCell longWaveV11 - colourAskV18| < colourSigmaV18 := by
  unfold colourAtCell colourCount longWaveV11 colourAskV18 colourSigmaV18
  rw [abs_lt]; constructor <;> norm_num

theorem share_closes_v18 :
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV18| < shareSigmaV18 := by
  unfold weakShare meanLoopWeightV11 shareAskV18 shareSigmaV18
  rw [abs_lt]; constructor <;> norm_num

theorem package_within_two_v18 :
    |lightAtCell longWaveV11 - photonAskV18| < 2 * photonSigmaV18 ∧
    |colourAtCell longWaveV11 - colourAskV18| < 2 * colourSigmaV18 ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV18| < 2 * shareSigmaV18 :=
  ⟨light_within_two_v18.2, lt_trans colour_closes_v18 (by unfold colourSigmaV18; norm_num),
    lt_trans share_closes_v18 (by unfold shareSigmaV18; norm_num)⟩

theorem alphaInv_from_record_v18 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV18 - 1370199 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV18
  rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV18 : ℝ := photonSigmaV18 / carrySlope

theorem alphaInvSigmaV18_value : |alphaInvSigmaV18 - 94 / 10000| < 1 / 10000 := by
  unfold alphaInvSigmaV18 photonSigmaV18 carrySlope
  rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_within_two_v18 :
    alphaInvSigmaV18 < |alphaInvAtRest (lightAtCell longWaveV11) photonAskV18 - alphaInvMeasured| ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV18 - alphaInvMeasured| < 2 * alphaInvSigmaV18 := by
  unfold alphaInvAtRest alphaInvSigmaV18 alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV18
    photonSigmaV18
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

def photonAskV18ReadingLow : ℝ := 8323966 / 1000000
def photonAskV18ReadingHigh : ℝ := 8324869 / 1000000
def photonSigmaV18Reading : ℝ := 573 / 1000000

theorem readings_range_v18 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV18ReadingLow - 1370260 / 10000| < 1 / 10000 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV18ReadingHigh - 1370146 / 10000| < 1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV18ReadingLow
    photonAskV18ReadingHigh
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem measured_above_every_reading_v18 :
    (alphaInvAtRest (lightAtCell longWaveV11) photonAskV18ReadingLow < alphaInvMeasured ∧
      13 / 10 * photonSigmaV18Reading < photonAskV18ReadingLow - lightAtCell longWaveV11 ∧
      photonAskV18ReadingLow - lightAtCell longWaveV11 < 3 * photonSigmaV18Reading) ∧
    (alphaInvAtRest (lightAtCell longWaveV11) photonAskV18ReadingHigh < alphaInvMeasured ∧
      13 / 10 * photonSigmaV18Reading < photonAskV18ReadingHigh - lightAtCell longWaveV11 ∧
      photonAskV18ReadingHigh - lightAtCell longWaveV11 < 3 * photonSigmaV18Reading) := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV18ReadingLow
    photonAskV18ReadingHigh photonSigmaV18Reading
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num

theorem lattice_moved_conditional_v18 :
    |lightAtCell longWaveV11 - (photonAskV18 - 7 / 100000 * (10888 / 1000))| < 7 / 10 * photonSigmaV18 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) (photonAskV18 - 7 / 100000 * (10888 / 1000)) - 1370294 / 10000| <
        1 / 10000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV18 photonSigmaV18
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

def hadronicAskedV18 : ℝ := 279388 / 10000000
def hadronicAskedV18Sigma : ℝ := 485 / 10000000
def hadronicAskedLedgerV18 : ℝ := 279289 / 10000000
def hadronicAskedLedgerV18Sigma : ℝ := 453 / 10000000

theorem hadronicAskedV18_is_shift :
    |hadronicAskedV18 - (hadronicAskedV17 + lightComputedSinceV17 / (10888 / 1000))| < 1 / 1000000 := by
  unfold hadronicAskedV18 hadronicAskedV17 lightComputedSinceV17
  rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedV18Sigma_from_light :
    |((10888 / 1000) * hadronicAskedV18Sigma) ^ 2 - (photonSigmaV18 ^ 2 - ((10888 / 1000) * hadronicLatticeSigma) ^ 2)| <
      2 / 1000000000 := by
  unfold hadronicAskedV18Sigma photonSigmaV18 hadronicLatticeSigma
  rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedLedgerV18_is_shift :
    |hadronicAskedLedgerV18 - (hadronicAskedV18 - 99 / 10000000)| < 1 / 10000000 := by
  unfold hadronicAskedLedgerV18 hadronicAskedV18
  rw [abs_lt]; constructor <;> norm_num

theorem fails_below_v18 (h : ℝ) (hh : h < 276053 / 10000000) :
    9 * (hadronicAskedV18Sigma ^ 2 + (1 / 10000) ^ 2) < (hadronicAskedV18 - h) ^ 2 := by
  unfold hadronicAskedV18 hadronicAskedV18Sigma
  have : (3335 : ℝ) / 10000000 < 279388 / 10000000 - h := by linarith
  have h0 : (0 : ℝ) ≤ 3335 / 10000000 := by norm_num
  nlinarith

theorem fails_above_v18 (h : ℝ) (hh : 282723 / 10000000 < h) :
    9 * (hadronicAskedV18Sigma ^ 2 + (1 / 10000) ^ 2) < (h - hadronicAskedV18) ^ 2 := by
  unfold hadronicAskedV18 hadronicAskedV18Sigma
  have : (3335 : ℝ) / 10000000 < h - 279388 / 10000000 := by linarith
  have h0 : (0 : ℝ) ≤ 3335 / 10000000 := by norm_num
  nlinarith

theorem fails_below_v18_5e5 (h : ℝ) (hh : h < 277298 / 10000000) :
    9 * (hadronicAskedV18Sigma ^ 2 + (5 / 100000) ^ 2) < (hadronicAskedV18 - h) ^ 2 := by
  unfold hadronicAskedV18 hadronicAskedV18Sigma
  have : (2090 : ℝ) / 10000000 < 279388 / 10000000 - h := by linarith
  have h0 : (0 : ℝ) ≤ 2090 / 10000000 := by norm_num
  nlinarith

theorem fails_above_v18_5e5 (h : ℝ) (hh : 281478 / 10000000 < h) :
    9 * (hadronicAskedV18Sigma ^ 2 + (5 / 100000) ^ 2) < (h - hadronicAskedV18) ^ 2 := by
  unfold hadronicAskedV18 hadronicAskedV18Sigma
  have : (2090 : ℝ) / 10000000 < h - 279388 / 10000000 := by linarith
  have h0 : (0 : ℝ) ≤ 2090 / 10000000 := by norm_num
  nlinarith

theorem closes_of_reading_v18 (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV18| < 2 * photonSigmaV18 ∧
      |alphaInvAtRest x photonAskV18 - alphaInvMeasured| < 2 * alphaInvSigmaV18 := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  exact ⟨light_within_two_v18.2, alphaInv_within_two_v18.2⟩

def photonAskV19First : ℝ := 8324089 / 1000000
def photonSigmaV19First : ℝ := 575 / 1000000
def photonAskV19Second : ℝ := 8324505 / 1000000
def photonSigmaV19Second : ℝ := 577 / 1000000

def colourAskV19First : ℝ := 4163561 / 1000000
def colourSigmaV19First : ℝ := 4976 / 1000000
def colourAskV19Second : ℝ := 4164435 / 1000000
def colourSigmaV19Second : ℝ := 4977 / 1000000

def shareAskV19First : ℝ := 4674905 / 10000000
def shareSigmaV19First : ℝ := 584 / 10000000
def shareAskV19Second : ℝ := 4675171 / 10000000
def shareSigmaV19Second : ℝ := 585 / 10000000

def lightComputedSinceV17First : ℝ := -781 / 10000000
def lightComputedSinceV17Second : ℝ := 3378 / 10000000

def lightStretchLineV19First : ℝ := 448 / 10000000
def lightStretchLineV19Second : ℝ := 677 / 10000000

theorem photonAskV19_is_v17_plus_computed :
    |photonAskV19First - (photonAskV17 + lightComputedSinceV17First)| < 1 / 1000000 ∧
      |photonAskV19Second - (photonAskV17 + lightComputedSinceV17Second)| < 1 / 1000000 := by
  unfold photonAskV19First photonAskV19Second photonAskV17 lightComputedSinceV17First lightComputedSinceV17Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem photonSigmaV19_is_quadrature :
    |photonSigmaV19First ^ 2 - (photonSigmaV11 ^ 2 + lightTopScalarLineV18 ^ 2 + lightStretchLineV19First ^ 2)| <
        1 / 1000000000 ∧
      |photonSigmaV19Second ^ 2 - (photonSigmaV11 ^ 2 + lightTopScalarLineV18 ^ 2 + lightStretchLineV19Second ^ 2)| <
        1 / 1000000000 := by
  unfold photonSigmaV19First photonSigmaV19Second photonSigmaV11 lightTopScalarLineV18 lightStretchLineV19First
    lightStretchLineV19Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem light_below_v19 :
    (319 / 200 * photonSigmaV19First < photonAskV19First - lightAtCell longWaveV11 ∧
      photonAskV19First - lightAtCell longWaveV11 < 321 / 200 * photonSigmaV19First) ∧
    (463 / 200 * photonSigmaV19Second < photonAskV19Second - lightAtCell longWaveV11 ∧
      photonAskV19Second - lightAtCell longWaveV11 < 93 / 40 * photonSigmaV19Second) := by
  unfold lightAtCell lightCount longWaveV11 photonAskV19First photonSigmaV19First photonAskV19Second photonSigmaV19Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem light_within_two_v19_first :
    photonSigmaV19First < |lightAtCell longWaveV11 - photonAskV19First| ∧
      |lightAtCell longWaveV11 - photonAskV19First| < 2 * photonSigmaV19First := by
  unfold lightAtCell lightCount longWaveV11 photonAskV19First photonSigmaV19First
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem light_within_three_v19_second :
    2 * photonSigmaV19Second < |lightAtCell longWaveV11 - photonAskV19Second| ∧
      |lightAtCell longWaveV11 - photonAskV19Second| < 3 * photonSigmaV19Second := by
  unfold lightAtCell lightCount longWaveV11 photonAskV19Second photonSigmaV19Second
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem colour_below_v19 :
    (79 / 200 * colourSigmaV19First < colourAskV19First - colourAtCell longWaveV11 ∧
      colourAskV19First - colourAtCell longWaveV11 < 81 / 200 * colourSigmaV19First) ∧
    (113 / 200 * colourSigmaV19Second < colourAskV19Second - colourAtCell longWaveV11 ∧
      colourAskV19Second - colourAtCell longWaveV11 < 23 / 40 * colourSigmaV19Second) := by
  unfold colourAtCell colourCount longWaveV11 colourAskV19First colourSigmaV19First colourAskV19Second colourSigmaV19Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem share_below_v19 :
    (33 / 200 * shareSigmaV19First < shareAskV19First - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) ∧
      shareAskV19First - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) < 7 / 40 * shareSigmaV19First) ∧
    (5 / 8 * shareSigmaV19Second < shareAskV19Second - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) ∧
      shareAskV19Second - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) < 127 / 200 * shareSigmaV19Second) := by
  unfold weakShare meanLoopWeightV11 shareAskV19First shareSigmaV19First shareAskV19Second shareSigmaV19Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem package_within_two_v19_first :
    |lightAtCell longWaveV11 - photonAskV19First| < 2 * photonSigmaV19First ∧
    |colourAtCell longWaveV11 - colourAskV19First| < 2 * colourSigmaV19First ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV19First| < 2 * shareSigmaV19First := by
  refine ⟨light_within_two_v19_first.2, ?_, ?_⟩
  · unfold colourAtCell colourCount longWaveV11 colourAskV19First colourSigmaV19First
    rw [abs_lt]; constructor <;> norm_num
  · unfold weakShare meanLoopWeightV11 shareAskV19First shareSigmaV19First
    rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_from_record_v19 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV19First - 1370244 / 10000| < 1 / 20000 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV19Second - 1370192 / 10000| < 1 / 20000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV19First photonAskV19Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV19First : ℝ := photonSigmaV19First / carrySlope
def alphaInvSigmaV19Second : ℝ := photonSigmaV19Second / carrySlope

theorem alphaInvSigmaV19_values :
    |alphaInvSigmaV19First - 72 / 10000| < 1 / 20000 ∧ |alphaInvSigmaV19Second - 73 / 10000| < 1 / 20000 := by
  unfold alphaInvSigmaV19First alphaInvSigmaV19Second photonSigmaV19First photonSigmaV19Second carrySlope
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem measured_above_both_v19 :
    (319 / 200 * alphaInvSigmaV19First <
        alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV19First ∧
      alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV19First < 321 / 200 * alphaInvSigmaV19First) ∧
    (463 / 200 * alphaInvSigmaV19Second <
        alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV19Second ∧
      alphaInvMeasured - alphaInvAtRest (lightAtCell longWaveV11) photonAskV19Second < 93 / 40 * alphaInvSigmaV19Second) := by
  unfold alphaInvAtRest alphaInvSigmaV19First alphaInvSigmaV19Second alphaInvMeasured carrySlope lightAtCell lightCount
    longWaveV11 photonAskV19First photonAskV19Second photonSigmaV19First photonSigmaV19Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem lattice_moved_conditional_v19 :
    (|alphaInvAtRest (lightAtCell longWaveV11) (photonAskV19First - 7 / 100000 * (10888 / 1000)) - 1370340 / 10000| <
        1 / 20000 ∧
      11 / 40 * photonSigmaV19First <
        (photonAskV19First - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 ∧
      (photonAskV19First - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 < 57 / 200 * photonSigmaV19First) ∧
    (|alphaInvAtRest (lightAtCell longWaveV11) (photonAskV19Second - 7 / 100000 * (10888 / 1000)) - 1370288 / 10000| <
        1 / 20000 ∧
      199 / 200 * photonSigmaV19Second <
        (photonAskV19Second - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 ∧
      (photonAskV19Second - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 < 201 / 200 * photonSigmaV19Second) := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV19First photonSigmaV19First
    photonAskV19Second photonSigmaV19Second
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

def hadronicAskedV19First : ℝ := 279056 / 10000000
def hadronicAskedV19FirstSigma : ℝ := 197 / 10000000
def hadronicAskedV19Second : ℝ := 279438 / 10000000
def hadronicAskedV19SecondSigma : ℝ := 202 / 10000000
def hadronicAskedLedgerV19First : ℝ := 278957 / 10000000
def hadronicAskedLedgerV19FirstSigma : ℝ := 95 / 10000000
def hadronicAskedLedgerV19Second : ℝ := 279339 / 10000000
def hadronicAskedLedgerV19SecondSigma : ℝ := 105 / 10000000

theorem hadronicAskedV19_is_lattice_plus_distance :
    |hadronicAskedV19First - (hadronicLattice + (photonAskV19First - lightAtCell longWaveV11) / (10888 / 1000))| <
        5 / 100000000 ∧
      |hadronicAskedV19Second - (hadronicLattice + (photonAskV19Second - lightAtCell longWaveV11) / (10888 / 1000))| <
        5 / 100000000 := by
  unfold hadronicAskedV19First hadronicAskedV19Second hadronicLattice photonAskV19First photonAskV19Second lightAtCell
    lightCount longWaveV11
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedV19Sigma_from_light :
    |((10888 / 1000) * hadronicAskedV19FirstSigma) ^ 2 -
        (photonSigmaV19First ^ 2 - ((10888 / 1000) * hadronicLatticeSigma) ^ 2)| < 2 / 1000000000 ∧
      |((10888 / 1000) * hadronicAskedV19SecondSigma) ^ 2 -
        (photonSigmaV19Second ^ 2 - ((10888 / 1000) * hadronicLatticeSigma) ^ 2)| < 2 / 1000000000 := by
  unfold hadronicAskedV19FirstSigma hadronicAskedV19SecondSigma photonSigmaV19First photonSigmaV19Second hadronicLatticeSigma
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedLedgerV19_is_shift :
    |hadronicAskedLedgerV19First - (hadronicAskedV19First - 99 / 10000000)| < 1 / 10000000 ∧
      |hadronicAskedLedgerV19Second - (hadronicAskedV19Second - 99 / 10000000)| < 1 / 10000000 := by
  unfold hadronicAskedLedgerV19First hadronicAskedLedgerV19Second hadronicAskedV19First hadronicAskedV19Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem closes_of_reading_v19_first (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV19First| < 2 * photonSigmaV19First ∧
      |alphaInvAtRest x photonAskV19First - alphaInvMeasured| < 2 * alphaInvSigmaV19First := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  refine ⟨light_within_two_v19_first.2, ?_⟩
  unfold alphaInvAtRest alphaInvSigmaV19First alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV19First
    photonSigmaV19First
  rw [abs_lt]; constructor <;> norm_num

theorem within_three_of_reading_v19_second (x : ℝ) (h : LightAtCellReadingV11 x) :
    (2 * photonSigmaV19Second < |x - photonAskV19Second| ∧ |x - photonAskV19Second| < 3 * photonSigmaV19Second) ∧
      (2 * alphaInvSigmaV19Second < |alphaInvAtRest x photonAskV19Second - alphaInvMeasured| ∧
        |alphaInvAtRest x photonAskV19Second - alphaInvMeasured| < 3 * alphaInvSigmaV19Second) := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  refine ⟨light_within_three_v19_second, ?_⟩
  unfold alphaInvAtRest alphaInvSigmaV19Second alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11
    photonAskV19Second photonSigmaV19Second
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

def photonAskV192First : ℝ := 832407724 / 100000000
def photonSigmaV192First : ℝ := 5744 / 10000000
def photonAskV192Second : ℝ := 832449312 / 100000000
def photonSigmaV192Second : ℝ := 5766 / 10000000

def colourAskV192First : ℝ := 41635520 / 10000000
def colourSigmaV192First : ℝ := 49761 / 10000000
def colourAskV192Second : ℝ := 41644262 / 10000000
def colourSigmaV192Second : ℝ := 49772 / 10000000

def shareAskV192First : ℝ := 4674908 / 10000000
def shareSigmaV192First : ℝ := 584 / 10000000
def shareAskV192Second : ℝ := 4675174 / 10000000
def shareSigmaV192Second : ℝ := 585 / 10000000

def lightSecondOrderShiftsV192First : ℝ := 26390 / 100000000
def lightSecondOrderShiftsV192Second : ℝ := 67978 / 100000000

def lightTopScalarComputedV192 : ℝ := -120 / 10000000

theorem photonAskV192_is_first_order_plus_shifts :
    |photonAskV192First - (photonAskV12 + lightSecondOrderShiftsV192First)| < 1 / 10000000 ∧
      |photonAskV192Second - (photonAskV12 + lightSecondOrderShiftsV192Second)| < 1 / 10000000 := by
  unfold photonAskV192First photonAskV192Second photonAskV12 lightSecondOrderShiftsV192First lightSecondOrderShiftsV192Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem photonAskV192_is_v19_plus_top :
    |photonAskV192First - (photonAskV19First + lightTopScalarComputedV192)| < 1 / 1000000 ∧
      |photonAskV192Second - (photonAskV19Second + lightTopScalarComputedV192)| < 1 / 1000000 := by
  unfold photonAskV192First photonAskV192Second photonAskV19First photonAskV19Second lightTopScalarComputedV192
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem photonSigmaV192_is_quadrature :
    |photonSigmaV192First ^ 2 - (photonSigmaV11 ^ 2 + lightStretchLineV19First ^ 2)| < 1 / 1000000000 ∧
      |photonSigmaV192Second ^ 2 - (photonSigmaV11 ^ 2 + lightStretchLineV19Second ^ 2)| < 1 / 1000000000 := by
  unfold photonSigmaV192First photonSigmaV192Second photonSigmaV11 lightStretchLineV19First lightStretchLineV19Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem light_below_v192 :
    (63 / 40 * photonSigmaV192First < photonAskV192First - lightAtCell longWaveV11 ∧
      photonAskV192First - lightAtCell longWaveV11 < 317 / 200 * photonSigmaV192First) ∧
    (459 / 200 * photonSigmaV192Second < photonAskV192Second - lightAtCell longWaveV11 ∧
      photonAskV192Second - lightAtCell longWaveV11 < 461 / 200 * photonSigmaV192Second) := by
  unfold lightAtCell lightCount longWaveV11 photonAskV192First photonSigmaV192First photonAskV192Second photonSigmaV192Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem light_within_two_v192_first :
    photonSigmaV192First < |lightAtCell longWaveV11 - photonAskV192First| ∧
      |lightAtCell longWaveV11 - photonAskV192First| < 2 * photonSigmaV192First := by
  unfold lightAtCell lightCount longWaveV11 photonAskV192First photonSigmaV192First
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem light_within_three_v192_second :
    2 * photonSigmaV192Second < |lightAtCell longWaveV11 - photonAskV192Second| ∧
      |lightAtCell longWaveV11 - photonAskV192Second| < 3 * photonSigmaV192Second := by
  unfold lightAtCell lightCount longWaveV11 photonAskV192Second photonSigmaV192Second
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem colour_below_v192 :
    (79 / 200 * colourSigmaV192First < colourAskV192First - colourAtCell longWaveV11 ∧
      colourAskV192First - colourAtCell longWaveV11 < 81 / 200 * colourSigmaV192First) ∧
    (113 / 200 * colourSigmaV192Second < colourAskV192Second - colourAtCell longWaveV11 ∧
      colourAskV192Second - colourAtCell longWaveV11 < 23 / 40 * colourSigmaV192Second) := by
  unfold colourAtCell colourCount longWaveV11 colourAskV192First colourSigmaV192First colourAskV192Second colourSigmaV192Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem share_below_v192 :
    (7 / 40 * shareSigmaV192First < shareAskV192First - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) ∧
      shareAskV192First - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) < 37 / 200 * shareSigmaV192First) ∧
    (5 / 8 * shareSigmaV192Second < shareAskV192Second - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) ∧
      shareAskV192Second - weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) < 127 / 200 * shareSigmaV192Second) := by
  unfold weakShare meanLoopWeightV11 shareAskV192First shareSigmaV192First shareAskV192Second shareSigmaV192Second
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem package_within_two_v192_first :
    |lightAtCell longWaveV11 - photonAskV192First| < 2 * photonSigmaV192First ∧
    |colourAtCell longWaveV11 - colourAskV192First| < 2 * colourSigmaV192First ∧
    |weakShare (4 * meanLoopWeightV11 / (meanLoopWeightV11 + 3)) - shareAskV192First| < 2 * shareSigmaV192First := by
  refine ⟨light_within_two_v192_first.2, ?_, ?_⟩
  · unfold colourAtCell colourCount longWaveV11 colourAskV192First colourSigmaV192First
    rw [abs_lt]; constructor <;> norm_num
  · unfold weakShare meanLoopWeightV11 shareAskV192First shareSigmaV192First
    rw [abs_lt]; constructor <;> norm_num

theorem alphaInv_from_record_v192 :
    |alphaInvAtRest (lightAtCell longWaveV11) photonAskV192First - 1370246 / 10000| < 1 / 20000 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV192Second - 1370193 / 10000| < 1 / 20000 := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV192First photonAskV192Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

def alphaInvSigmaV192First : ℝ := photonSigmaV192First / carrySlope
def alphaInvSigmaV192Second : ℝ := photonSigmaV192Second / carrySlope

theorem alphaInvSigmaV192_values :
    |alphaInvSigmaV192First - 72 / 10000| < 1 / 20000 ∧ |alphaInvSigmaV192Second - 73 / 10000| < 1 / 20000 := by
  unfold alphaInvSigmaV192First alphaInvSigmaV192Second photonSigmaV192First photonSigmaV192Second carrySlope
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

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

theorem lattice_moved_conditional_v192 :
    (|alphaInvAtRest (lightAtCell longWaveV11) (photonAskV192First - 7 / 100000 * (10888 / 1000)) - 1370341 / 10000| <
        1 / 20000 ∧
      51 / 200 * photonSigmaV192First <
        (photonAskV192First - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 ∧
      (photonAskV192First - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 < 53 / 200 * photonSigmaV192First) ∧
    (|alphaInvAtRest (lightAtCell longWaveV11) (photonAskV192Second - 7 / 100000 * (10888 / 1000)) - 1370289 / 10000| <
        1 / 20000 ∧
      39 / 40 * photonSigmaV192Second <
        (photonAskV192Second - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 ∧
      (photonAskV192Second - 7 / 100000 * (10888 / 1000)) - lightAtCell longWaveV11 < 197 / 200 * photonSigmaV192Second) := by
  unfold alphaInvAtRest alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV192First photonSigmaV192First
    photonAskV192Second photonSigmaV192Second
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

def hadronicAskedV192First : ℝ := 279045076 / 10000000000
def hadronicAskedV192FirstSigma : ℝ := 195451 / 10000000000
def hadronicAskedV192Second : ℝ := 279427031 / 10000000000
def hadronicAskedV192SecondSigma : ℝ := 200942 / 10000000000
def hadronicAskedLedgerV192First : ℝ := 278946076 / 10000000000
def hadronicAskedLedgerV192FirstSigma : ℝ := 91891 / 10000000000
def hadronicAskedLedgerV192Second : ℝ := 279328031 / 10000000000
def hadronicAskedLedgerV192SecondSigma : ℝ := 103057 / 10000000000

theorem hadronicAskedV192_printed :
    (|hadronicAskedV192First - 27905 / 1000000| < 1 / 2000000 ∧ |hadronicAskedV192FirstSigma - 20 / 1000000| < 1 / 2000000) ∧
    (|hadronicAskedV192Second - 27943 / 1000000| < 1 / 2000000 ∧ |hadronicAskedV192SecondSigma - 20 / 1000000| < 1 / 2000000) ∧
    (|hadronicAskedLedgerV192First - 27895 / 1000000| < 1 / 2000000 ∧
      |hadronicAskedLedgerV192FirstSigma - 9 / 1000000| < 1 / 2000000) ∧
    (|hadronicAskedLedgerV192Second - 27933 / 1000000| < 1 / 2000000 ∧
      |hadronicAskedLedgerV192SecondSigma - 10 / 1000000| < 1 / 2000000) := by
  unfold hadronicAskedV192First hadronicAskedV192FirstSigma hadronicAskedV192Second hadronicAskedV192SecondSigma
    hadronicAskedLedgerV192First hadronicAskedLedgerV192FirstSigma hadronicAskedLedgerV192Second hadronicAskedLedgerV192SecondSigma
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

theorem hadronicAskedV192_is_lattice_plus_distance :
    |hadronicAskedV192First - (hadronicLattice + (photonAskV192First - lightAtCell longWaveV11) / (10888 / 1000))| <
        5 / 100000000 ∧
      |hadronicAskedV192Second - (hadronicLattice + (photonAskV192Second - lightAtCell longWaveV11) / (10888 / 1000))| <
        5 / 100000000 := by
  unfold hadronicAskedV192First hadronicAskedV192Second hadronicLattice photonAskV192First photonAskV192Second lightAtCell
    lightCount longWaveV11
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedV192Sigma_from_light :
    |((10888 / 1000) * hadronicAskedV192FirstSigma) ^ 2 -
        (photonSigmaV192First ^ 2 - ((10888 / 1000) * hadronicLatticeSigma) ^ 2)| < 2 / 1000000000 ∧
      |((10888 / 1000) * hadronicAskedV192SecondSigma) ^ 2 -
        (photonSigmaV192Second ^ 2 - ((10888 / 1000) * hadronicLatticeSigma) ^ 2)| < 2 / 1000000000 := by
  unfold hadronicAskedV192FirstSigma hadronicAskedV192SecondSigma photonSigmaV192First photonSigmaV192Second hadronicLatticeSigma
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem hadronicAskedLedgerV192_is_shift :
    |hadronicAskedLedgerV192First - (hadronicAskedV192First - 99 / 10000000)| < 1 / 1000000000 ∧
      |hadronicAskedLedgerV192Second - (hadronicAskedV192Second - 99 / 10000000)| < 1 / 1000000000 := by
  unfold hadronicAskedLedgerV192First hadronicAskedLedgerV192Second hadronicAskedV192First hadronicAskedV192Second
  constructor
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem closes_of_reading_v192_first (x : ℝ) (h : LightAtCellReadingV11 x) :
    |x - photonAskV192First| < 2 * photonSigmaV192First ∧
      |alphaInvAtRest x photonAskV192First - alphaInvMeasured| < 2 * alphaInvSigmaV192First := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  refine ⟨light_within_two_v192_first.2, ?_⟩
  unfold alphaInvAtRest alphaInvSigmaV192First alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11 photonAskV192First
    photonSigmaV192First
  rw [abs_lt]; constructor <;> norm_num

theorem within_three_of_reading_v192_second (x : ℝ) (h : LightAtCellReadingV11 x) :
    (2 * photonSigmaV192Second < |x - photonAskV192Second| ∧ |x - photonAskV192Second| < 3 * photonSigmaV192Second) ∧
      (2 * alphaInvSigmaV192Second < |alphaInvAtRest x photonAskV192Second - alphaInvMeasured| ∧
        |alphaInvAtRest x photonAskV192Second - alphaInvMeasured| < 3 * alphaInvSigmaV192Second) := by
  have hx : x = lightAtCell longWaveV11 := h
  subst hx
  refine ⟨light_within_three_v192_second, ?_⟩
  unfold alphaInvAtRest alphaInvSigmaV192Second alphaInvMeasured carrySlope lightAtCell lightCount longWaveV11
    photonAskV192Second photonSigmaV192Second
  constructor <;> norm_num [abs_of_neg, abs_of_pos]

theorem alphaInv_v20_headline_unchanged :
    (|alphaInvAtRest (lightAtCell longWaveV11) photonAskV192First - 1370246 / 10000| < 1 / 20000 ∧
      |alphaInvAtRest (lightAtCell longWaveV11) photonAskV192Second - 1370193 / 10000| < 1 / 20000) ∧
    (|alphaInvSigmaV192First - 72 / 10000| < 1 / 20000 ∧
      |alphaInvSigmaV192Second - 73 / 10000| < 1 / 20000) :=
  ⟨alphaInv_from_record_v192, alphaInvSigmaV192_values⟩

def ColourLinksNearNoTurnAtCell (groundRead : ℝ) : Prop := 1 / 3 < groundRead

def oneCountI1 (ξ D : ℚ) : ℚ := -(D - 2) * ((D - 1) * ξ - (D - 5)) / 16

def oneCountI2 (ξ D : ℚ) : ℚ := (D - 24) / 12 + (ξ - 1) * (D - 4) / 24

def oneCountTwoCycleMass (ξ D : ℚ) : ℚ := -8 * oneCountI1 ξ D * oneCountI2 ξ D

theorem v20_one_count_sharpening (ξ : ℚ) :
    oneCountI2 ξ 4 = -5 / 3 ∧
      (oneCountI1 ξ 4 = 0 ↔ ξ = -1 / 3) ∧
      (0 ≤ ξ → oneCountTwoCycleMass ξ 4 ≤ -5 / 3 ∧ oneCountTwoCycleMass ξ 4 ≠ 0) ∧
      (-76 / 3 : ℚ) = (19 / 17) * (-68 / 3) ∧
      (-68 / 3 : ℚ) = -(1 / 2) * (34 / 3) * 2 ^ 2 := by
  refine ⟨by unfold oneCountI2; ring, ?_, ?_, by norm_num, by norm_num⟩
  · unfold oneCountI1
    constructor
    · intro h; linarith
    · intro h; rw [h]; norm_num
  · intro hξ
    have hm : oneCountTwoCycleMass ξ 4 = -5 * ξ - 5 / 3 := by
      unfold oneCountTwoCycleMass oneCountI1 oneCountI2; ring
    rw [hm]
    exact ⟨by linarith, by linarith⟩

def TwoCyclePlacementOpen (δ : ℝ) : Prop := δ = -678 / 10000 ∨ δ = 37779 / 100000

theorem two_cycle_placement_open_has_two_distinct_branches :
    TwoCyclePlacementOpen (-678 / 10000) ∧ TwoCyclePlacementOpen (37779 / 100000) ∧
      (-678 / 10000 : ℝ) ≠ 37779 / 100000 :=
  ⟨Or.inl rfl, Or.inr rfl, by norm_num⟩

theorem v20_additions_rational_identities :
    ((19 / 2 : ℚ) + 11 / 6 = 34 / 3) ∧
      ((6 : ℚ) + 6 - 2 / 3 = 34 / 3) ∧
      ((49 / 12 : ℚ) * 2 ^ 2 - (1 / 2) * 2 - 4 = 34 / 3) ∧
      ((34 / 3 : ℚ) * 3 ^ 2 / (11 / 3 * 3) ^ 2 = 102 / 121) ∧
      (((34 / 3 : ℚ) * 3 ^ 2 - 12 * (1 / 2) * ((10 / 3) * 3 + 2 * ((3 ^ 2 - 1) / (2 * 3)))) /
          (11 / 3 * 3 - 2 / 3 * 6) ^ 2 = 26 / 49) ∧
      (∀ k n : ℕ, 1 ≤ n → 4 * k + 1 ≠ 2 ^ n) ∧
      ((7 - 3 * (1 / 97 : ℚ)) / (15 - 9 * (1 / 97)) = 338 / 723) ∧
      ((7 - 3 * (1 / 128 : ℚ)) / (15 - 9 * (1 / 128)) = 893 / 1911) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro k n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

end

end RecognitionPhysics.Constants.FineStructureOnTheRecord
