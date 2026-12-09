import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part14 : verifyBranch [true, true, true, false] = true := by
  native_decide

end WordOrderFour.Checks
