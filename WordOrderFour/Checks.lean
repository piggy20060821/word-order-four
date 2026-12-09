import WordOrderFour.Checks.Part00
import WordOrderFour.Checks.Part01
import WordOrderFour.Checks.Part02
import WordOrderFour.Checks.Part03
import WordOrderFour.Checks.Part04
import WordOrderFour.Checks.Part05
import WordOrderFour.Checks.Part06
import WordOrderFour.Checks.Part07
import WordOrderFour.Checks.Part08
import WordOrderFour.Checks.Part09
import WordOrderFour.Checks.Part10
import WordOrderFour.Checks.Part11
import WordOrderFour.Checks.Part12
import WordOrderFour.Checks.Part13
import WordOrderFour.Checks.Part14
import WordOrderFour.Checks.Part15

namespace WordOrderFour

/-- The full integer certificate, assembled from its sixteen subtrees. -/
theorem tree_certificate : checkTree otherVertices {0} initialCol 0 = true := by
  apply reassemble 4
  intro bs h
  have shape : ∃ a b c d : Bool, bs = [a,b,c,d] := by
    rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
    all_goals first | exact ⟨_, _, _, _, rfl⟩ | simp at h
  obtain ⟨a,b,c,d,rfl⟩ := shape
  change verifyBranch [a,b,c,d] = true
  cases a <;> cases b <;> cases c <;> cases d
  · exact WordOrderFour.Checks.part00
  · exact WordOrderFour.Checks.part01
  · exact WordOrderFour.Checks.part02
  · exact WordOrderFour.Checks.part03
  · exact WordOrderFour.Checks.part04
  · exact WordOrderFour.Checks.part05
  · exact WordOrderFour.Checks.part06
  · exact WordOrderFour.Checks.part07
  · exact WordOrderFour.Checks.part08
  · exact WordOrderFour.Checks.part09
  · exact WordOrderFour.Checks.part10
  · exact WordOrderFour.Checks.part11
  · exact WordOrderFour.Checks.part12
  · exact WordOrderFour.Checks.part13
  · exact WordOrderFour.Checks.part14
  · exact WordOrderFour.Checks.part15

end WordOrderFour
