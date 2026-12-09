import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part00 : verifyBranch [false, false, false, false] = true := by
  native_decide

end WordOrderFour.Checks
