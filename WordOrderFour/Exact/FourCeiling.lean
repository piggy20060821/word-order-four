/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Four

/-!
# The sharp finite bound on diagonal blocks

The incremental cost update and the induction over choices adapt
WordOrderFour.Finite to a lower bound on the cost of a single subset.
-/
namespace Exact.Four
open Finset WordOrderFour

def checkCap : List V → ℕ → Vector ℕ 24 → ℕ → Bool
  | [], j, _, h => decide (72*j*(j-1) ≤ 1960 + 23*h)
  | x :: xs, j, cs, h =>
    checkCap xs j cs h &&
    checkCap xs (j+1) (addCol x cs) (h+2*cs[x.val])

set_option maxHeartbeats 0 in
private theorem tree : checkCap otherVertices 1 initialCol 0 = true := by native_decide

private def cols (A : Finset V) : Vector Nat 24 :=
  Vector.ofFn fun v => ∑ u ∈ A, distN u v

private theorem cols_insert (A : Finset V) (x : V) (hx : x ∉ A) :
    addCol x (cols A) = cols (insert x A) := by
  ext i hi
  simp [addCol, cols, Finset.sum_insert hx, add_comm]

private theorem pairCost_insert (A : Finset V) (x : V) (hx : x ∉ A) :
    pairCost (insert x A) (insert x A) = pairCost A A + 2 * (cols A)[x.val] := by
  simp only [pairCost, cols, Vector.getElem_ofFn]
  rw [Finset.sum_insert hx]
  simp only [Finset.sum_insert hx, dist_diag, zero_add, Finset.sum_add_distrib]
  have h : (∑ j ∈ A, distN x j) = ∑ j ∈ A, distN j x :=
    Finset.sum_congr rfl fun j _ => dist_symm x j
  rw [h]
  simp only [Fin.eta]
  omega

private theorem selectLeaf (xs : List V) (A B : Finset V)
    (hstart : A ⊆ B) (hrest : ∀ b ∈ B, b ∈ A ∨ b ∈ xs)
    (hn : xs.Nodup) (hd : ∀ x ∈ xs, x ∉ A)
    (hcheck : checkCap xs A.card (cols A) (pairCost A A) = true) :
    72*B.card*(B.card-1) ≤ 1960 + 23*pairCost B B := by
  induction xs generalizing A with
  | nil =>
    have hBA : B ⊆ A := fun b hb => (hrest b hb).resolve_right (by simp)
    have hAB := Finset.Subset.antisymm hstart hBA
    subst A
    simpa [checkCap] using hcheck
  | cons x xs ih =>
    simp only [checkCap, Bool.and_eq_true] at hcheck
    have hxA := hd x (by simp)
    have hxrest : x ∉ xs := (List.nodup_cons.mp hn).1
    have hn' : xs.Nodup := (List.nodup_cons.mp hn).2
    by_cases hx : x ∈ B
    · have hsub : insert x A ⊆ B := Finset.insert_subset hx hstart
      have hr : ∀ b ∈ B, b ∈ insert x A ∨ b ∈ xs := by
        intro b hb
        rcases hrest b hb with ha | hxs
        · exact Or.inl (mem_insert_of_mem ha)
        · simpa [Finset.mem_insert, List.mem_cons, or_assoc, or_left_comm] using
            (Or.inr hxs : b ∈ A ∨ b ∈ x :: xs)
      have hd' : ∀ y ∈ xs, y ∉ insert x A := by
        intro y hy
        simp only [mem_insert, not_or]
        exact ⟨fun e => hxrest (e ▸ hy), hd y (by simp [hy])⟩
      apply ih _ hsub hr hn' hd'
      simpa only [card_insert_of_notMem hxA, cols_insert A x hxA, ← pairCost_insert A x hxA] using hcheck.2
    · have hr : ∀ b ∈ B, b ∈ A ∨ b ∈ xs := by
        intro b hb
        rcases hrest b hb with ha | hxs
        · exact Or.inl ha
        · exact Or.inr ((List.mem_cons.mp hxs).resolve_left (fun e => hx (e ▸ hb)))
      exact ih A hstart hr hn' (fun y hy => hd y (by simp [hy])) hcheck.1

private theorem leaf_certificate (A : Finset V) (ha : 0 ∈ A) :
    72*A.card*(A.card-1) ≤ 1960 + 23*pairCost A A := by
  have hc : checkCap otherVertices ({0}:Finset V).card (cols {0}) (pairCost {0} {0}) = true := by
    have hi : cols {0} = initialCol := by ext i hi; simp [cols, initialCol]
    simpa [hi, pairCost] using tree
  apply selectLeaf otherVertices {0} A (singleton_subset_iff.mpr ha) _ _ _ hc
  · intro b hb
    by_cases h : b = 0
    · simp [h]
    · right
      simp [otherVertices, h]
  · decide
  · intro x hx
    simpa [otherVertices] using hx

private theorem moved_cost (k : V) (A B : Finset V) :
    pairCost (A.map (moveEquiv k).toEmbedding) (B.map (moveEquiv k).toEmbedding) =
      pairCost A B := by simp [pairCost, Finset.sum_map]

theorem ceiling (S : Finset V) :
    72*S.card*(S.card-1) ≤ 1960 + 23*block distN S S := by
  change _ ≤ 1960 + 23*pairCost S S
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    let e := (moveEquiv x).toEmbedding
    have hz : 0 ∈ S.map e := mem_map.mpr ⟨x,hx,move_self x⟩
    simpa [e,moved_cost] using leaf_certificate (S.map e) hz
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- All orders with the first constituent preceding the second. -/
def witness : Finset V := univ.filter fun v => rankPosition v 0 < rankPosition v 1

theorem exact_witness : witness.card = 12 ∧ block distN witness witness = 328 := by
  native_decide

end Exact.Four
