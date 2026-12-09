import WordOrderFour.Finite

namespace WordOrderFour

open scoped BigOperators
open Finset

def costFrom (f : V → V) (a b : V) : ℕ :=
  ∑ x : V, ∑ y : V, if x ≤ a ∧ y ≤ b then distN (f x) (f y) else 0

abbrev costN (σ : Equiv.Perm V) (a b : V) : ℕ := costFrom σ a b

def offN (a b : V) : ℕ :=
  ∑ x : V, ∑ y : V, if (x ≤ a ∧ y ≤ b) ∧ x ≠ y then 1 else 0

private def rankPrefix (a : V) : Finset V := univ.filter (· ≤ a)

private def positions (σ : Equiv.Perm V) (a : V) : Finset V :=
  (rankPrefix a).map σ.toEmbedding

private theorem positions_cost (σ : Equiv.Perm V) (a b : V) :
    pairCost (positions σ a) (positions σ b) = costN σ a b := by
  simp only [pairCost, positions, rankPrefix, Finset.sum_map, Equiv.coe_toEmbedding,
    Finset.sum_filter, costFrom]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ≤ a <;> simp [hx]

private theorem prefix_size (σ : Equiv.Perm V) (a : V) :
    (positions σ a).card = a.val + 1 := by
  simp only [positions, Finset.card_map]
  exact (by native_decide : ∀ a : V, (rankPrefix a).card = a.val + 1) a

private theorem prefix_mono (σ : Equiv.Perm V) : Monotone (positions σ) := by
  intro i j hij
  apply (Finset.map_subset_map (f := σ.toEmbedding)).2
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hij⟩

private theorem cost_symm (f : V → V) (a b : V) : costFrom f a b = costFrom f b a := by
  unfold costFrom
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases ha : y ≤ a <;> by_cases hb : x ≤ b <;>
    simp [ha, hb, dist_symm (f y) (f x)]

private theorem off_symm (a b : V) : offN a b = offN b a :=
  (by native_decide : ∀ a b : V, offN a b = offN b a) a b

/-- These are exactly the rank pairs allowed to have zero certified slack. -/
def zeroAllowed (a b : V) : Prop :=
  a = 23 ∨ b = 23 ∨ (a.val ≤ 1 ∧ b.val ≤ 1) ∨ (21 ≤ a.val ∧ 21 ≤ b.val)

instance (a b : V) : Decidable (zeroAllowed a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _) ∨ (_ ∧ _)))

private theorem zeroAllowed_symm (a b : V) : zeroAllowed a b ↔ zeroAllowed b a := by
  simp only [zeroAllowed, and_comm (b := b.val ≤ 1), and_comm (b := 21 ≤ b.val)]
  tauto

private theorem certRows : ∀ a b : V, a ≤ b →
    49 * tab (a.val + 1) (b.val + 1) + 66 * costFrom refMap a b ≤ 360 * offN a b ∧
    (¬ zeroAllowed a b →
      49 * tab (a.val + 1) (b.val + 1) + 66 * costFrom refMap a b < 360 * offN a b) := by
  native_decide

private theorem coefficient_ordered (σ : Equiv.Perm V) (a b : V) (hab : a ≤ b) :
    49 * costN σ a b + 66 * costN refOrder a b ≤ 360 * offN a b ∧
    (¬ zeroAllowed a b → 49 * costN σ a b + 66 * costN refOrder a b < 360 * offN a b) := by
  have h := table_bound _ _ (prefix_mono σ hab)
  rw [positions_cost, prefix_size, prefix_size] at h
  have href : costN refOrder a b = costFrom refMap a b := rfl
  have hc := certRows a b hab
  rw [href]
  constructor
  · have hc₀ := hc.1
    omega
  · intro hno
    have hc₁ := hc.2 hno
    omega

theorem coefficient (σ : Equiv.Perm V) (a b : V) :
    49 * costN σ a b + 66 * costN refOrder a b ≤ 360 * offN a b ∧
    (¬ zeroAllowed a b → 49 * costN σ a b + 66 * costN refOrder a b < 360 * offN a b) := by
  rcases le_total a b with hab | hba
  · exact coefficient_ordered σ a b hab
  · have h := coefficient_ordered σ b a hba
    rw [show costN σ b a = costN σ a b from cost_symm (fun i => σ i) b a,
      show costN refOrder b a = costN refOrder a b from cost_symm (fun i => refOrder i) b a,
      off_symm b a, zeroAllowed_symm b a] at h
    exact h

theorem layer_bound (σ : Equiv.Perm V) (a b : V) :
    49 * costN σ a b + 66 * costN refOrder a b ≤ 360 * offN a b :=
  (coefficient σ a b).1

end WordOrderFour
