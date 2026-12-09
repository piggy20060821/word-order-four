import WordOrderFour.Checks

namespace WordOrderFour

open scoped BigOperators
open Finset

def pairCost (A B : Finset V) : ℕ := ∑ i ∈ A, ∑ j ∈ B, distN i j

private theorem pairCost_symm (A B : Finset V) : pairCost A B = pairCost B A := by
  unfold pairCost
  rw [Finset.sum_comm]
  simp_rw [dist_symm]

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
    (hn : xs.Nodup) (hd : ∀ x ∈ xs, x ∉ A) (hsize : B.card ≤ 12)
    (hcheck : checkTree xs A (cols A) (pairCost A A) = true) :
    checkLeaf B (cols B) (pairCost B B) = true := by
  induction xs generalizing A with
  | nil =>
    have hBA : B ⊆ A := fun b hb => (hrest b hb).resolve_right (by simp)
    have hAB := Finset.Subset.antisymm hstart hBA
    subst A
    simpa [checkTree, hsize] using hcheck
  | cons x xs ih =>
    have hA : A.card ≤ 12 := (Finset.card_le_card hstart).trans hsize
    simp only [checkTree, if_pos hA, Bool.and_eq_true] at hcheck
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
      simpa only [cols_insert A x hxA, ← pairCost_insert A x hxA] using hcheck.2
    · have hr : ∀ b ∈ B, b ∈ A ∨ b ∈ xs := by
        intro b hb
        rcases hrest b hb with ha | hxs
        · exact Or.inl ha
        · exact Or.inr ((List.mem_cons.mp hxs).resolve_left (fun e => hx (e ▸ hb)))
      exact ih A hstart hr hn' (fun y hy => hd y (by simp [hy])) hcheck.1

private theorem leaf_certificate (A : Finset V) (ha : 0 ∈ A) (hs : A.card ≤ 12) :
    checkLeaf A (cols A) (pairCost A A) = true := by
  have hc : checkTree otherVertices {0} (cols {0}) (pairCost {0} {0}) = true := by
    have hi : cols {0} = initialCol := by ext i hi; simp [cols, initialCol]
    simpa [hi, pairCost] using tree_certificate
  apply selectLeaf otherVertices {0} A (singleton_subset_iff.mpr ha) _ _ _ hs hc
  · intro b hb
    by_cases h : b = 0
    · simp [h]
    · right
      simp [otherVertices, h]
  · decide
  · intro x hx
    simpa [otherVertices] using hx

private theorem anchored_bound (A B : Finset V) (ha : 0 ∈ A) (hAB : A ⊆ B)
    (hsize : A.card + B.card ≤ 24) : pairCost A B ≤ tab A.card B.card := by
  let E := B \ A
  let k := B.card - A.card
  let values := outsideValues A (cols A)
  let t := (values.mergeSort (fun a b => decide (b ≤ a)))[k - 1]?.getD 0
  have hi : A.card ≤ B.card := card_le_card hAB
  have h12 : A.card ≤ 12 := by omega
  have hk : k ∈ List.range (25 - 2 * A.card) := by simp [k]; omega
  have ht : pairCost A A + k * t + (∑ v ∈ outside A, ((cols A)[v.val] - t)) ≤
      tab A.card B.card := by
    have hh := List.all_eq_true.mp (show checkLeaf A (cols A) (pairCost A A) = true from
      leaf_certificate A ha h12) k hk
    change decide (pairCost A A + k * t + (∑ v ∈ outside A, ((cols A)[v.val] - t)) ≤
      tab A.card (A.card + k)) = true at hh
    have he : A.card + k = B.card := by dsimp [k]; omega
    simpa [he] using of_decide_eq_true hh
  have he : E.card = k := Finset.card_sdiff_of_subset hAB
  have hpart : pairCost A B = pairCost A A + ∑ v ∈ E, (cols A)[v.val] := by
    unfold pairCost
    rw [Finset.sum_comm (s := A) (t := B)]
    simp only [cols, Vector.getElem_ofFn]
    rw [Finset.sum_comm (s := A) (t := A), add_comm]
    exact (Finset.sum_sdiff hAB).symm
  have hout : E ⊆ outside A := by
    intro v hv
    simpa [outside] using (mem_sdiff.mp hv).2
  have hsum : (∑ v ∈ E, (cols A)[v.val]) ≤
      k * t + (∑ v ∈ outside A, ((cols A)[v.val] - t)) := by
    calc
      _ ≤ ∑ v ∈ E, (t + (((cols A)[v.val] - t))) :=
        Finset.sum_le_sum fun _ _ => by omega
      _ = k * t + (∑ v ∈ E, (((cols A)[v.val] - t))) := by
        simp [Finset.sum_add_distrib, he, Nat.nsmul_eq_mul]
      _ ≤ k * t + (∑ v ∈ outside A, (((cols A)[v.val] - t))) :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset hout) _
  rw [hpart]
  omega

private theorem moved_cost (k : V) (A B : Finset V) :
    pairCost (A.map (moveEquiv k).toEmbedding) (B.map (moveEquiv k).toEmbedding) =
      pairCost A B := by simp [pairCost, Finset.sum_map]

private theorem half_bound (A B : Finset V) (hAB : A ⊆ B)
    (hsize : A.card + B.card ≤ 24) : pairCost A B ≤ tab A.card B.card := by
  by_cases he : A.Nonempty
  · obtain ⟨k, hk⟩ := he
    let e := (moveEquiv k).toEmbedding
    have ha : 0 ∈ A.map e := mem_map.mpr ⟨k, hk, move_self k⟩
    have hb : A.map e ⊆ B.map e := Finset.map_subset_map.mpr hAB
    simpa [e, moved_cost] using anchored_bound (A.map e) (B.map e) ha hb (by simpa)
  · have h : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [h, pairCost]

private theorem cost_univ (A : Finset V) : pairCost A univ = 72 * A.card := by
  simp [pairCost, dist_rows, Nat.nsmul_eq_mul, Nat.mul_comm]

private theorem cost_split (A B : Finset V) :
    pairCost A B + pairCost A (outside B) = 72 * A.card := by
  rw [← cost_univ A]
  simp only [pairCost, ← Finset.sum_add_distrib, outside]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ B)

/-- Exhaustive upper bound for any nested pair, with the large-size half obtained by complements. -/
theorem table_bound (A B : Finset V) (hAB : A ⊆ B) :
    pairCost A B ≤ tab A.card B.card := by
  by_cases hs : A.card + B.card ≤ 24
  · exact half_bound A B hAB hs
  · have ho (C : Finset V) : (outside C).card = 24 - C.card := by
      simp [outside, Finset.card_sdiff_of_subset]
    have hA : A.card ≤ 24 := by simpa using Finset.card_le_univ A
    have hB : B.card ≤ 24 := by simpa using Finset.card_le_univ B
    have hcomp : outside B ⊆ outside A := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _, fun ha => (mem_sdiff.mp hx).2 (hAB ha)⟩
    have hc := half_bound (outside B) (outside A) hcomp (by simp only [ho]; omega)
    simp only [ho] at hc
    have hx := cost_split A B
    have hy := cost_split (outside B) A
    rw [pairCost_symm (outside B) A, ho] at hy
    have hrec : ∀ i j : Fin 25, i ≤ j → 24 < i.val + j.val →
        tab i.val j.val = 72 * (i.val + j.val - 24) +
          tab (24 - j.val) (24 - i.val) := by native_decide
    have hr := hrec ⟨A.card, by omega⟩ ⟨B.card, by omega⟩
      (Finset.card_le_card hAB) (by change 24 < A.card + B.card; omega)
    change tab A.card B.card = 72 * (A.card + B.card - 24) +
      tab (24 - B.card) (24 - A.card) at hr
    omega

end WordOrderFour
