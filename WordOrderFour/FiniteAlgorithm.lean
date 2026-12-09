import WordOrderFour.Coefficients

namespace WordOrderFour

open scoped BigOperators
open Finset

def initialCol : Vector Nat 24 := Vector.ofFn fun v => distN 0 v

def addCol (x : V) (cs : Vector Nat 24) : Vector Nat 24 :=
  Vector.ofFn fun v => cs[v.val] + distN x v

def outside (A : Finset V) : Finset V := univ \ A

def outsideValues (A : Finset V) (cs : Vector Nat 24) : List Nat :=
  ((List.finRange 24).filter (fun v => decide (v ∉ A))).map fun v => cs[v.val]

/-- The threshold bound is valid for every choice of threshold. Sorting chooses a tight one. -/
def checkLeaf (A : Finset V) (cs : Vector Nat 24) (h : Nat) : Bool :=
  let values := outsideValues A cs
  let outs := outside A
  let i := A.card
  let sorted := values.mergeSort (fun a b => decide (b ≤ a))
  (List.range (25 - 2 * i)).all fun k =>
    let threshold := sorted[k - 1]?.getD 0
    decide (h + k * threshold + (∑ v ∈ outs, (cs[v.val] - threshold)) ≤
      tab i (i + k))

def checkTree : List V → Finset V → Vector Nat 24 → Nat → Bool
  | [], A, cs, h => if A.card ≤ 12 then checkLeaf A cs h else true
  | x :: xs, A, cs, h =>
    if A.card ≤ 12 then
      checkTree xs A cs h &&
        checkTree xs (insert x A) (addCol x cs) (h + 2 * cs[x.val])
    else true

def otherVertices : List V := (List.finRange 24).filter (· != 0)


/-- Evaluate the subtree selected by the initial include/exclude choices. -/
def descend : List Bool → List V → Finset V → Vector Nat 24 → Nat → Bool
  | [], xs, A, cs, h => checkTree xs A cs h
  | _ :: _, [], A, cs, h => checkTree [] A cs h
  | keep :: ks, x :: xs, A, cs, h =>
    if keep then descend ks xs (insert x A) (addCol x cs) (h + 2 * cs[x.val])
    else descend ks xs A cs h

/-- Splitting the executable check into subtrees permits parallel verification. -/
theorem reassemble (n : Nat) (xs : List V) (A : Finset V) (cs : Vector Nat 24) (h : Nat)
    (hc : ∀ bs : List Bool, bs.length = n → descend bs xs A cs h = true) :
    checkTree xs A cs h = true := by
  induction n generalizing xs A cs h with
  | zero => exact hc [] rfl
  | succ n ih =>
    cases xs with
    | nil =>
      have hseq := hc (List.replicate (n+1) false) (by simp)
      simpa only [List.replicate_succ, descend] using hseq
    | cons x xs =>
      by_cases hA : A.card ≤ 12
      · simp only [checkTree, if_pos hA, Bool.and_eq_true]
        constructor
        · apply ih
          intro bs hb
          simpa [descend] using hc (false :: bs) (by simp [hb])
        · apply ih
          intro bs hb
          simpa [descend] using hc (true :: bs) (by simp [hb])
      · simp [checkTree, hA]

def verifyBranch (bs : List Bool) : Bool := descend bs otherVertices {0} initialCol 0

end WordOrderFour
