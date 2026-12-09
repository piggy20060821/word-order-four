import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part04 : verifyBranch [false, true, false, false] = true := by
  native_decide

end WordOrderFour.Checks
