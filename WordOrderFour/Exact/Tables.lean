/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Design

namespace Exact
open Finset LayerStability
variable {m : ℕ}

def lookup (t : ℕ → ℕ → ℕ) (i j : Rank m) : ℕ :=
  t (min (i.val+1) (j.val+1)) (max (i.val+1) (j.val+1))

theorem prefix_estimate {d : Table m} (sym : ∀ i j, d i j = d j i)
    (count : ∀ i : Rank m, (initial i).card = i.val+1) {t : ℕ → ℕ → ℕ}
    (tab : ∀ S T : Finset (Rank m), S ⊆ T → block d S T ≤ t S.card T.card)
    (σ : Equiv.Perm (Rank m)) (i j : Rank m) :
    prefixSum d σ i j ≤ lookup t i j := by
  let sets (i : Rank m) := (initial i).map σ.toEmbedding
  have val : block d (sets i) (sets j) = prefixSum d σ i j := by
    rw [← prefix_block]
    simp only [block,sets,sum_map,Equiv.coe_toEmbedding]
  have n (a : Rank m) : (sets a).card = a.val+1 := by simp [sets,count]
  have mono : Monotone sets := by
    intro a b hab
    apply (map_subset_map (f:=σ.toEmbedding)).mpr
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hab⟩
  rw [← val]
  unfold lookup
  rcases le_total i j with a|a
  · have x := tab _ _ (mono a)
    have y : i.val+1 ≤ j.val+1 := Nat.succ_le_succ a
    simpa only [n,min_eq_left y,max_eq_right y] using x
  · have x := tab _ _ (mono a)
    have y : j.val+1 ≤ i.val+1 := Nat.succ_le_succ a
    rw [block_swap sym]
    simpa only [n,min_eq_right y,max_eq_left y] using x

end Exact
