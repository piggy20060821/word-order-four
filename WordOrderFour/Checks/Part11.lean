import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part11 : verifyBranch [true, false, true, true] = true := by
  native_decide

end WordOrderFour.Checks
