import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part01 : verifyBranch [false, false, false, true] = true := by
  native_decide

end WordOrderFour.Checks
