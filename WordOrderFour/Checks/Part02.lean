import WordOrderFour.FiniteAlgorithm

namespace WordOrderFour.Checks

set_option maxHeartbeats 0 in
theorem part02 : verifyBranch [false, false, true, false] = true := by
  native_decide

end WordOrderFour.Checks
