import Mathlib

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaReportedExitRateComparisonProbe

def reportedMaxEntropyExitRate : ℚ := 816053687 / 1000000000

def reportedRateWindowLower : ℚ := 86 / 100 - 2 / 100

theorem reported_maxEntropy_rate_below_window :
    reportedMaxEntropyExitRate < reportedRateWindowLower := by
  norm_num [reportedMaxEntropyExitRate, reportedRateWindowLower]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaReportedExitRateComparisonProbe
