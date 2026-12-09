import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part05 : verifyBranch [false, true, false, true] = true := by
  native_decide

end WordOrderFour.Checks
