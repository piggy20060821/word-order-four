import WordOrderFour.Perturbation

namespace WordOrderFour

open scoped BigOperators

noncomputable section

/-- Number of orders of strictly positive weight. -/
def support (p : V → ℝ) : ℕ :=
  ((Finset.univ : Finset V).filter (fun v => 0 < p v)).card

theorem support_perturb (c x y : ℝ) (a b : V) (hab : a ≠ b) :
    support (perturb c x y a b) =
      (if 0 < c then 22 else 0) + (if 0 < c+x then 1 else 0) +
      (if 0 < c+y then 1 else 0) := by
  classical
  let A := ((Finset.univ : Finset V).erase a).erase b
  have hA (i : V) : i ∈ A ↔ i ≠ a ∧ i ≠ b := by
    simp [A, and_comm]
  have hcard : A.card = 22 := by
    have h₁ : b ∈ (Finset.univ : Finset V).erase a := by simp [hab.symm]
    simp [A, Finset.card_erase_of_mem h₁]
  calc
    _ = ∑ i : V, (if 0 < perturb c x y a b i then 1 else 0) := by
      simp [support, Finset.sum_boole]
    _ = ∑ i : V, ((if i ∈ A then (if 0 < c then 1 else 0) else 0) +
        (if i = a then (if 0 < c+x then 1 else 0) else 0) +
        (if i = b then (if 0 < c+y then 1 else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : i = a
      · subst i
        simp [perturb, spike, hA, hab]
      · by_cases hb : i = b
        · subst i
          simp [perturb, spike, hA, hab.symm]
        · simp [perturb, spike, hA, ha, hb]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.sum_filter]
      have hfilter : ((Finset.univ : Finset V).filter (· ∈ A)) = A := by ext v; simp
      rw [hfilter]
      by_cases h : 0 < c <;> simp [h, hcard]

theorem perturb_support_cases (c x y : ℝ) (a b : V) (hab : a ≠ b)
    (hn : ∀ i, 0 ≤ perturb c x y a b i) (hxy : 0 < x*y) :
    support (perturb c x y a b) ∈ ({2, 22, 23, 24} : Finset ℕ) := by
  have hc : 0 ≤ c := by
    obtain ⟨i, hi, hj⟩ := (by native_decide : ∀ a b : V, ∃ i : V, i ≠ a ∧ i ≠ b) a b
    simpa [perturb, spike, hi, hj] using hn i
  rw [support_perturb c x y a b hab]
  rcases lt_or_eq_of_le hc with hpos | hzero
  · by_cases h₁ : 0 < c+x <;> by_cases h₂ : 0 < c+y <;> simp [hpos, h₁, h₂]
  · have hx : 0 ≤ x := by simpa [perturb, spike, hab, ← hzero] using hn a
    have hy : 0 ≤ y := by simpa [perturb, spike, hab.symm, ← hzero] using hn b
    have hx₁ : 0 < x := by nlinarith only [hx, hy, hxy]
    have hy₁ : 0 < y := by nlinarith only [hx, hy, hxy]
    simp [← hzero, hx₁, hy₁]

/-- Nonnegative unnormalized witnesses in the four support classes. -/
theorem attained_support_examples (m : ℕ) (hm : m ∈ ({2, 22, 23, 24} : Finset ℕ)) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ support p = m ∧
      L p < R p ∧ omega p = -(66/49 : ℝ) := by
  have hne : (0 : V) ≠ 23 := by decide
  have hrev : (23 : V) = reversed 0 := by decide
  have witness (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ c+x) (hy : 0 ≤ c+y)
      (hxy : 0 < x*y) :
      (∀ i, 0 ≤ perturb c x y 0 23 i) ∧
      L (perturb c x y 0 23) < R (perturb c x y 0 23) ∧
      omega (perturb c x y 0 23) = -(66/49 : ℝ) := by
    refine ⟨?_, (perturb_score_iff c x y 0 23 hne hxy.le).mpr ⟨hxy, hrev⟩⟩
    intro i
    by_cases ha : i = 0
    · subst i
      simpa [perturb, spike, hne] using hx
    · by_cases hb : i = 23
      · subst i
        simpa [perturb, spike, hne.symm] using hy
      · simpa [perturb, spike, ha, hb] using hc
  have make (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ c+x) (hy : 0 ≤ c+y)
      (hxy : 0 < x*y) (hs : support (perturb c x y 0 23) = m) :
      ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ support p = m ∧
        L p < R p ∧ omega p = -(66/49 : ℝ) := by
    obtain ⟨hpos, hscore⟩ := witness c x y hc hx hy hxy
    exact ⟨perturb c x y 0 23, hpos, hs, hscore⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · apply make 0 1 1 <;> norm_num [support_perturb, hne]
  · apply make 1 (-1) (-1) <;> norm_num [support_perturb, hne]
  · apply make 2 (-2) (-1) <;> norm_num [support_perturb, hne]
  · apply make 3 (-2) (-1) <;> norm_num [support_perturb, hne]

end

end WordOrderFour
