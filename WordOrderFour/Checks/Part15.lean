import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part15 : verifyBranch [true, true, true, true] = true := by
  native_decide

end WordOrderFour.Checks
