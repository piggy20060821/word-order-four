/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Tables
import WordOrderFour.Finite
import WordOrderFour.Geometry
import Mathlib.Tactic.FinCases

/-!
# Residual range for 24 orders of four constituents
-/
namespace Exact.Four
open Finset LayerStability WordOrderFour

def data : Design 23 where
  d := distN
  M := lookup tab
  f := refMap
  x := 0
  y := 1
  z := 23
  w := 22
  U := fun ok => if ok then {0,1} else {0}
  V := fun ok => if ok then {22,21} else {22}
  r := 72
  b := 6
  A := 49
  B := 66
  a := 49
  q := 4

theorem enumeration : data.valid := by native_decide

theorem maximum (σ : Equiv.Perm V) (i j : V) : prefixSum distN σ i j ≤ data.M i j := by
  exact prefix_estimate (m:=23) dist_symm
    (by native_decide : ∀ i : Rank 23, (initial i).card = i.val+1)
    (t:=tab) table_bound σ i j

end Exact.Four
