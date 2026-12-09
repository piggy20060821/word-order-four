import WordOrderFour.Base

/-! The exact mean over all relabelings of the 24 positions. -/

namespace WordOrderFour

open scoped BigOperators

private theorem sum_rotate {α β γ A : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid A] (f : α → β → γ → A) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem permute_pairs {A : Type*} [AddCommMonoid A]
    (e : Equiv.Perm V) (f : V → V → A) :
    (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (f (e i))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, f i j)

/-- Total distance of a fixed ordered pair under all relabelings. -/
private def pairWeight (i j : V) : ℕ :=
  ∑ σ : Equiv.Perm V, distN (σ.symm i) (σ.symm j)

private theorem pairWeight_perm (e : Equiv.Perm V) (i j : V) :
    pairWeight (e i) (e j) = pairWeight i j :=
  Fintype.sum_equiv (Equiv.mulLeft e.symm) _ _ (fun _ => rfl)

private theorem pairWeight_diag (i : V) : pairWeight i i = 0 := by
  simp [pairWeight]

/-- All ordered pairs of distinct positions lie in one orbit. -/
private theorem pairWeight_nondiag {i j : V} (h : i ≠ j) :
    pairWeight i j = pairWeight 0 1 := by
  let s := Equiv.swap (0 : V) i
  have hs : s 0 = i := Equiv.swap_apply_left ..
  have hi : i ≠ s 1 := by
    intro he
    have : (0 : V) = 1 := s.injective (hs.trans he)
    exact (by decide : (0 : V) ≠ 1) this
  let e := s.trans (Equiv.swap (s 1) j)
  have he0 : e 0 = i := by
    change Equiv.swap (s 1) j (s 0) = i
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hi h
  have he1 : e 1 = j := Equiv.swap_apply_left ..
  simpa only [he0, he1] using pairWeight_perm e 0 1

private theorem distinct_count (z : ℕ) :
    (∑ a : V, ∑ b : V, if a = b then 0 else z) = 552 * z := by
  have hrow (a : V) : (∑ b : V, if a = b then 0 else z) = 23*z := by
    have hcond (b : V) : (if a = b then 0 else z) =
        (if b ∈ (Finset.univ : Finset V).erase a then z else 0) := by
      by_cases h : a = b <;> simp [h, eq_comm]
    simp_rw [hcond]
    rw [← Finset.sum_filter]
    have hfilter : ((Finset.univ : Finset V).filter
        (fun x => x ∈ (Finset.univ : Finset V).erase a)) = Finset.univ.erase a := by
      ext x
      simp
    rw [hfilter]
    simp
  simp_rw [hrow]
  simp
  omega

private theorem pairWeight_eq (i j : V) :
    pairWeight i j = if i = j then 0 else 1942273257599706071040000 := by
  have equivariant (a b : V) :
      pairWeight a b = if a = b then 0 else pairWeight 0 1 := by
    split_ifs with h
    · subst b
      exact pairWeight_diag a
    · exact pairWeight_nondiag h
  have hdist : (∑ a : V, ∑ b : V, distN a b) = 1728 := by
    simp_rw [dist_rows]
    decide
  have htotal : (∑ a : V, ∑ b : V, pairWeight a b) = 620448401733239439360000 * 1728 := by
    unfold pairWeight
    rw [sum_rotate]
    simp_rw [permute_pairs _ distN, hdist]
    simp [Fintype.card_perm, Nat.factorial]
  have hcount : (∑ a : V, ∑ b : V, pairWeight a b) = 552 * pairWeight 0 1 := by
    calc
      _ = ∑ a : V, ∑ b : V, (if a = b then 0 else pairWeight 0 1) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact equivariant a b
      _ = _ := distinct_count _
  have heq : 552 * pairWeight 0 1 = 552 * 1942273257599706071040000 :=
    hcount.symm.trans (htotal.trans (by decide))
  have h01 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 552) heq
  rw [equivariant i j, h01]

private theorem D_reindexed (p : V → ℝ) (σ : Equiv.Perm V) :
    D (p ∘ σ) = ∑ i, ∑ j, p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ) := by
  simpa only [D, Function.comp_apply, Equiv.apply_symm_apply] using
    (permute_pairs σ.symm (fun i j => p (σ i) * p (σ j) * (distN i j : ℝ))).symm

/-- Exact uniform mean, with one term per permutation even when some weights coincide. -/
theorem random_mean_eq (p : V → ℝ) :
    (∑ σ : Equiv.Perm V, D (p ∘ σ)) / 620448401733239439360000 = R p := by
  have hpair (i j : V) :
      (∑ σ : Equiv.Perm V, p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ)) =
        (p i * p j - (if i = j then p i ^ 2 else 0)) * 1942273257599706071040000 := by
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    change p i * p j * (pairWeight i j : ℝ) = _
    rw [pairWeight_eq]
    split_ifs with h
    · subst j
      simp [sq]
    · norm_num
  have h : (∑ σ : Equiv.Perm V, D (p ∘ σ)) =
      ((∑ i, p i) ^ 2 - ∑ i, (p i)^2) * 1942273257599706071040000 := by
    simp_rw [D_reindexed]
    rw [← sum_rotate (fun i j (σ : Equiv.Perm V) =>
      p i * p j * (distN (σ.symm i) (σ.symm j) : ℝ))]
    simp_rw [hpair, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp [sq, Fintype.sum_mul_sum]
  rw [h, R]
  ring

end WordOrderFour
