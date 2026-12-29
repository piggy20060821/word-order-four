/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Tables
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Residual range for six word orders

Definitions of distance, score and the reference order coincide with the
earlier six-cycle development. All finite assumptions are checked here.
-/
namespace Exact.Three
open Finset LayerStability

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

abbrev V := Fin 6

def distN (i j : V) : ℕ :=
  min (i.val.dist j.val) (6 - i.val.dist j.val)

noncomputable def D (p : V → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * (distN i j : ℝ)

/-- The uniform-relabeling mean in closed form. See `random_mean_eq`. -/
noncomputable def R (p : V → ℝ) : ℝ :=
  (9/5 : ℝ) * ((∑ i, p i)^2 - ∑ i, (p i)^2)

noncomputable def L (p : V → ℝ) : ℝ :=
  ((Finset.univ : Finset (Equiv.Perm V)).image (fun (σ : Equiv.Perm V) => D (p ∘ σ))).min'
    (Finset.univ_nonempty.image _)

theorem L_le (p : V → ℝ) (σ : Equiv.Perm V) : L p ≤ D (p ∘ σ) := by
  unfold L
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩

noncomputable def omega (p : V → ℝ) : ℝ := (R p - D p) / (R p - L p)

/-- Positions of (subject, verb, object), in that order, in each of the six words
SVO, SOV, OSV, OVS, VOS, VSO. -/
def positions (v : V) : Fin 3 → Fin 3 :=
  (![![0, 1, 2], ![0, 2, 1], ![1, 2, 0],
     ![2, 1, 0], ![2, 0, 1], ![1, 0, 2]] : Fin 6 → Fin 3 → Fin 3) v

/-- Kendall distance is the number of pairs of constituents in opposite order. -/
def inversionDistance (v w : V) : ℕ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    if a < b ∧ (decide (positions v a < positions v b) !=
                 decide (positions w a < positions w b)) = true then 1 else 0

theorem distance_is_inversion_count : ∀ v w : V, distN v w = inversionDistance v w := by
  decide

theorem positions_are_permutations : ∀ v : V, Function.Bijective (positions v) := by
  decide

theorem positions_distinguish_orders : Function.Injective positions := by
  decide

theorem all_orders_represented (σ : Equiv.Perm (Fin 3)) : ∃ v : V, positions v = σ := by
  revert σ
  decide

/-- Rank-to-position map for the fixed arrangement 0, 1, 5, 2, 4, 3. -/
def refOrder : Equiv.Perm V :=
  (Equiv.swap (2 : V) 5).trans (Equiv.swap 2 3)

def reversed (i : V) : V := ⟨(i.val+3)%6, by omega⟩

theorem reversal_positions : ∀ i : V, ∀ x : Fin 3,
    (positions (reversed i) x).val = 2 - (positions i x).val := by decide

theorem distance_three_iff : ∀ a b : V, distN a b = 3 ↔ b = reversed a := by decide
theorem dist_symm : ∀ a b : V, distN a b = distN b a := by decide
theorem dist_diag : ∀ a : V, distN a a = 0 := by decide
theorem dist_rows : ∀ a : V, ∑ b, distN a b = 9 := by decide
theorem dist_bounds : ∀ {a b : V}, a ≠ b → 1 ≤ distN a b ∧ distN a b ≤ 3 := by decide

def tab (a b : ℕ) : ℕ :=
  if a = 0 then 0 else
  let i := a - 1
  let j := b - 1
  match i, j with
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 8 | 0, 5 => 9
  | 1, 1 => 6 | 1, 2 => 9 | 1, 3 => 12 | 1, 4 => 16 | 1, 5 => 18
  | 2, 2 => 12 | 2, 3 => 18 | 2, 4 => 23 | 2, 5 => 27
  | 3, 3 => 24 | 3, 4 => 30 | 3, 5 => 36
  | 4, 4 => 36 | 4, 5 => 45
  | 5, 5 => 54
  | _, _ => 0

theorem table_bound : ∀ S T : Finset V, S ⊆ T → block distN S T ≤ tab S.card T.card := by
  native_decide

def data : Design 5 where
  d := distN
  M := lookup tab
  f := refOrder
  x := 0
  y := 1
  z := 5
  w := 4
  U := fun ok => if ok then {0,1} else {0}
  V := fun ok => if ok then {4,3} else {4}
  r := 9
  b := 3
  A := 2
  B := 3
  a := 10
  q := 11

theorem enumeration : data.valid := by native_decide

theorem maximum (σ : Equiv.Perm V) (i j : V) : prefixSum distN σ i j ≤ data.M i j := by
  exact prefix_estimate (m:=5) dist_symm
    (by decide : ∀ i : Rank 5, (initial i).card = i.val+1)
    (t:=tab) table_bound σ i j

attribute [local irreducible] L

private theorem extremes (s : V → ℝ) (h l : Bool) :
    (s 0 - s 5) - mass (properGap (m:=5) s) (data.U h) =
        (if h then s 2 else s 1) - s 5 ∧
    (s 0 - s 5) - mass (properGap (m:=5) s) (data.V l) =
        s 0 - (if l then s 3 else s 4) := by
  have g (i : Fin 5) : properGap s i = s i.castSucc - s i.succ := gap_up s i
  constructor
  · cases h
    · change _ - mass _ {0} = s 1 - s 5
      rw [mass,sum_singleton,g]
      change (s 0 - s 5) - (s 0 - s 1) = _
      ring
    · change _ - mass _ {0,1} = s 2 - s 5
      rw [mass,sum_insert (by decide),sum_singleton,g,g]
      change (s 0 - s 5) - ((s 0 - s 1) + (s 1 - s 2)) = _
      ring
  · cases l
    · change _ - mass _ {4} = s 0 - s 4
      rw [mass,sum_singleton,g]
      change (s 0 - s 5) - (s 4 - s 5) = _
      ring
    · change _ - mass _ {4,3} = s 0 - s 3
      rw [mass,sum_insert (by decide),sum_singleton,g,g]
      change (s 0 - s 5) - ((s 4 - s 5) + (s 3 - s 4)) = _
      ring

/-- In any nonincreasing arrangement the residual range has one of the
four indicated upper bounds. Two exceptions must be reverses. -/
theorem sorted (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : L p < R p)
    (σ : Equiv.Perm V) (hs : Antitone (p ∘ σ)) :
    let s := p ∘ σ
    let b := (11/5) * (omega p + 3/2) * (s 0 - s 5)
    s 1 - s 5 ≤ b ∨ (σ 1 = reversed (σ 0) ∧ s 2 - s 5 ≤ b) ∨
      s 0 - s 4 ≤ b ∨ (σ 4 = reversed (σ 5) ∧ s 0 - s 3 ≤ b) := by
  let h := decide (σ 1 = reversed (σ 0))
  let l := decide (σ 4 = reversed (σ 5))
  have below (i j : V) (ij : i ≠ j) (hn : decide (σ j = reversed (σ i)) = false) :
      distN (σ i) (σ j) < 3 := by
    have e := (dist_bounds (σ.injective.ne ij)).2
    exact lt_of_le_of_ne e (fun t => of_decide_eq_false hn ((distance_three_iff _ _).mp t))
  have b := data.from_tables (by decide) (by decide) (by decide) (by decide)
    (by change ((10:ℕ):ℝ)/((11:ℕ):ℝ) ≤ ((3:ℕ):ℝ); norm_num) dist_symm
    dist_diag dist_rows (by decide) (by decide)
    refOrder.bijective enumeration (σ:=σ) (p:=p) (R:=R p) (L:=L p)
    (ε:=omega p + 3/2) hp hs (L_le p)
    (by change _ = ((9:ℕ):ℝ)/((5:ℕ):ℝ) * _; norm_num [R])
    hd (by change omega p + 3/2 = omega p + ((3:ℕ):ℝ)/((2:ℕ):ℝ);norm_num)
    (h:=h) (l:=l) (below 0 1 (by decide)) (below 5 4 (by decide)) (maximum σ)
  have c : (data.A:ℝ)/((data.a:ℝ)/data.q) = 11/5 := by
    change ((2:ℕ):ℝ)/(((10:ℕ):ℝ)/((11:ℕ):ℝ)) = 11/5
    norm_num
  rw [c] at b
  have e := extremes (p ∘ σ) h l
  rcases le_total (mass (properGap (p ∘ σ)) (data.V l)) (mass (properGap (p ∘ σ)) (data.U h)) with a|a
  · rw [max_eq_left a] at b
    have g := e.1.symm.trans_le b
    split at g
    · rename_i he
      exact .inr (.inl ⟨of_decide_eq_true he,g⟩)
    · exact .inl g
  · rw [max_eq_right a] at b
    have g := e.2.symm.trans_le b
    split at g
    · rename_i he
      exact .inr (.inr (.inr ⟨of_decide_eq_true he,g⟩))
    · exact .inr (.inr (.inl g))

theorem stability (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : L p < R p) :
    ∃ σ : Equiv.Perm V, Antitone (p ∘ σ) ∧
      let s := p ∘ σ
      let b := (11/5) * (omega p + 3/2) * (s 0 - s 5)
      s 1 - s 5 ≤ b ∨ (σ 1 = reversed (σ 0) ∧ s 2 - s 5 ≤ b) ∨
        s 0 - s 4 ≤ b ∨ (σ 4 = reversed (σ 5) ∧ s 0 - s 3 ≤ b) := by
  let σ := Tuple.sort (fun i => -(p i))
  have h : Antitone (p ∘ σ) := fun _ _ a =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) a)
  exact ⟨σ,h,sorted p hp hd σ h⟩

end Exact.Three
