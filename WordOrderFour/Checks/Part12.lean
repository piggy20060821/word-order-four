import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part12 : verifyBranch [true, true, false, false] = true := by
  native_decide

end WordOrderFour.Checks
