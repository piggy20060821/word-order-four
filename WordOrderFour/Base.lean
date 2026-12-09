import Mathlib.Data.Nat.Dist
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin


namespace WordOrderFour

open scoped BigOperators

abbrev V := Fin 24

def orders : Array (Array Nat) := #[#[ 1, 2, 3, 4 ],
  #[ 1, 2, 4, 3 ],
  #[ 1, 3, 2, 4 ],
  #[ 1, 3, 4, 2 ],
  #[ 1, 4, 2, 3 ],
  #[ 1, 4, 3, 2 ],
  #[ 2, 1, 3, 4 ],
  #[ 2, 1, 4, 3 ],
  #[ 2, 3, 1, 4 ],
  #[ 2, 3, 4, 1 ],
  #[ 2, 4, 1, 3 ],
  #[ 2, 4, 3, 1 ],
  #[ 3, 1, 2, 4 ],
  #[ 3, 1, 4, 2 ],
  #[ 3, 2, 1, 4 ],
  #[ 3, 2, 4, 1 ],
  #[ 3, 4, 1, 2 ],
  #[ 3, 4, 2, 1 ],
  #[ 4, 1, 2, 3 ],
  #[ 4, 1, 3, 2 ],
  #[ 4, 2, 1, 3 ],
  #[ 4, 2, 3, 1 ],
  #[ 4, 3, 1, 2 ],
  #[ 4, 3, 2, 1 ]]

private def refIndex : Array Nat := #[0, 2, 6, 12, 1, 3, 4, 8, 9, 7, 14, 11, 15, 5, 19, 18, 13, 10, 20, 22, 16, 21, 17, 23]

/-- Number of discordant pairs of constituents. -/
def discord (p q : Array Nat) : Nat := Id.run do
  let mut total := 0
  for x in [0:4] do
    for y in [x+1:4] do
      if decide (p[x]! < p[y]!) != decide (q[x]! < q[y]!) then
        total := total + 1
  return total


private def dmat : Array (Array Nat) := orders.map (fun p => orders.map (discord p))

/-- Kendall distance on rank vectors of the 24 permutations of four constituents. -/
def distN (i j : V) : ℕ := (dmat[i.val]!)[j.val]!

def refMap (i : V) : V := ⟨refIndex[i.val]! % 24, Nat.mod_lt _ (by decide)⟩

private theorem ref_injective : Function.Injective refMap := by
  intro i j h
  have H : ∀ i j : V, refMap i = refMap j → i = j := by native_decide
  exact H i j h

noncomputable def refOrder : Equiv.Perm V :=
  Equiv.ofBijective refMap (Finite.injective_iff_bijective.mp ref_injective)

@[simp] theorem refOrder_apply (i : V) : refOrder i = refMap i := rfl

theorem dist_properties : (∀ i j : V, distN i j = distN j i) ∧
    (∀ i : V, distN i i = 0) ∧
    (∀ i j : V, i ≠ j → 1 ≤ distN i j ∧ distN i j ≤ 6) ∧
    (∀ i : V, (∑ j : V, distN i j) = 72) ∧ distN 0 1 = 1 ∧ distN 0 23 = 6 := by
  native_decide

theorem dist_symm (i j : V) : distN i j = distN j i := dist_properties.1 i j
@[simp] theorem dist_diag (i : V) : distN i i = 0 := dist_properties.2.1 i
theorem dist_bounds {i j : V} (h : i ≠ j) : 1 ≤ distN i j ∧ distN i j ≤ 6 :=
  dist_properties.2.2.1 i j h
theorem dist_rows (i : V) : (∑ j, distN i j) = 72 := dist_properties.2.2.2.1 i
theorem dist_adjacent : distN 0 1 = 1 := dist_properties.2.2.2.2.1
theorem dist_opposite : distN 0 23 = 6 := dist_properties.2.2.2.2.2

/-- For vertex k, permute the four rank coordinates so that its row is the identity. -/
private def movedRanks : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22],
  #[2, 4, 0, 5, 1, 3, 8, 10, 6, 11, 7, 9, 14, 16, 12, 17, 13, 15, 20, 22, 18, 23, 19, 21],
  #[4, 2, 5, 0, 3, 1, 10, 8, 11, 6, 9, 7, 16, 14, 17, 12, 15, 13, 22, 20, 23, 18, 21, 19],
  #[3, 5, 1, 4, 0, 2, 9, 11, 7, 10, 6, 8, 15, 17, 13, 16, 12, 14, 21, 23, 19, 22, 18, 20],
  #[5, 3, 4, 1, 2, 0, 11, 9, 10, 7, 8, 6, 17, 15, 16, 13, 14, 12, 23, 21, 22, 19, 20, 18],
  #[6, 7, 12, 13, 18, 19, 0, 1, 14, 15, 20, 21, 2, 3, 8, 9, 22, 23, 4, 5, 10, 11, 16, 17],
  #[7, 6, 13, 12, 19, 18, 1, 0, 15, 14, 21, 20, 3, 2, 9, 8, 23, 22, 5, 4, 11, 10, 17, 16],
  #[12, 18, 6, 19, 7, 13, 14, 20, 0, 21, 1, 15, 8, 22, 2, 23, 3, 9, 10, 16, 4, 17, 5, 11],
  #[18, 12, 19, 6, 13, 7, 20, 14, 21, 0, 15, 1, 22, 8, 23, 2, 9, 3, 16, 10, 17, 4, 11, 5],
  #[13, 19, 7, 18, 6, 12, 15, 21, 1, 20, 0, 14, 9, 23, 3, 22, 2, 8, 11, 17, 5, 16, 4, 10],
  #[19, 13, 18, 7, 12, 6, 21, 15, 20, 1, 14, 0, 23, 9, 22, 3, 8, 2, 17, 11, 16, 5, 10, 4],
  #[8, 10, 14, 16, 20, 22, 2, 4, 12, 17, 18, 23, 0, 5, 6, 11, 19, 21, 1, 3, 7, 9, 13, 15],
  #[10, 8, 16, 14, 22, 20, 4, 2, 17, 12, 23, 18, 5, 0, 11, 6, 21, 19, 3, 1, 9, 7, 15, 13],
  #[14, 20, 8, 22, 10, 16, 12, 18, 2, 23, 4, 17, 6, 19, 0, 21, 5, 11, 7, 13, 1, 15, 3, 9],
  #[20, 14, 22, 8, 16, 10, 18, 12, 23, 2, 17, 4, 19, 6, 21, 0, 11, 5, 13, 7, 15, 1, 9, 3],
  #[16, 22, 10, 20, 8, 14, 17, 23, 4, 18, 2, 12, 11, 21, 5, 19, 0, 6, 9, 15, 3, 13, 1, 7],
  #[22, 16, 20, 10, 14, 8, 23, 17, 18, 4, 12, 2, 21, 11, 19, 5, 6, 0, 15, 9, 13, 3, 7, 1],
  #[9, 11, 15, 17, 21, 23, 3, 5, 13, 16, 19, 22, 1, 4, 7, 10, 18, 20, 0, 2, 6, 8, 12, 14],
  #[11, 9, 17, 15, 23, 21, 5, 3, 16, 13, 22, 19, 4, 1, 10, 7, 20, 18, 2, 0, 8, 6, 14, 12],
  #[15, 21, 9, 23, 11, 17, 13, 19, 3, 22, 5, 16, 7, 18, 1, 20, 4, 10, 6, 12, 0, 14, 2, 8],
  #[21, 15, 23, 9, 17, 11, 19, 13, 22, 3, 16, 5, 18, 7, 20, 1, 10, 4, 12, 6, 14, 0, 8, 2],
  #[17, 23, 11, 21, 9, 15, 16, 22, 5, 19, 3, 13, 10, 20, 4, 18, 1, 7, 8, 14, 2, 12, 0, 6],
  #[23, 17, 21, 11, 15, 9, 22, 16, 19, 5, 13, 3, 20, 10, 18, 4, 7, 1, 14, 8, 12, 2, 6, 0]]


def move (k i : V) : V := ⟨(movedRanks[k.val]!)[i.val]! % 24, Nat.mod_lt _ (by decide)⟩

private theorem move_properties :
    (∀ k, move k k = 0) ∧
    (∀ k i j, move k i = move k j → i = j) ∧
    (∀ k i j, distN (move k i) (move k j) = distN i j) := by
  native_decide

noncomputable def moveEquiv (k : V) : Equiv.Perm V :=
  Equiv.ofBijective (move k) (Finite.injective_iff_bijective.mp (move_properties.2.1 k))

@[simp] theorem move_self (k : V) : moveEquiv k k = 0 := move_properties.1 k
@[simp] theorem move_dist (k i j : V) :
    distN (moveEquiv k i) (moveEquiv k j) = distN i j := move_properties.2.2 k i j

noncomputable def D (p : V → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * (distN i j : ℝ)

/-- The uniform-relabeling mean in closed form. See `random_mean_eq`. -/
noncomputable def R (p : V → ℝ) : ℝ :=
  (72/23 : ℝ) * ((∑ i, p i)^2 - ∑ i, (p i)^2)

noncomputable def L (p : V → ℝ) : ℝ :=
  ((Finset.univ : Finset (Equiv.Perm V)).image (fun (σ : Equiv.Perm V) => D (p ∘ σ))).min'
    (Finset.univ_nonempty.image _)

theorem L_le (p : V → ℝ) (σ : Equiv.Perm V) : L p ≤ D (p ∘ σ) := by
  unfold L
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩

theorem le_L (p : V → ℝ) (c : ℝ) (h : ∀ σ : Equiv.Perm V, c ≤ D (p ∘ σ)) :
    c ≤ L p := by
  unfold L
  apply Finset.le_min'
  intro y hy
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
  exact h σ

noncomputable def omega (p : V → ℝ) : ℝ := (R p - D p) / (R p - L p)

end WordOrderFour
