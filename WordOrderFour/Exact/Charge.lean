/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Weights

/-!
# Charging an endpoint pair that is short of the diameter
-/
namespace Exact
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def block (d : I → I → ℕ) (S T : Finset I) : ℕ := ∑ i ∈ S, ∑ j ∈ T, d i j

omit [Fintype I] [DecidableEq I] in
theorem block_swap {d : I → I → ℕ} (hs : ∀ i j, d i j = d j i) (S T : Finset I) :
    block d S T = block d T S := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => hs _ _)

theorem split_block {d : I → I → ℕ} {r : ℕ} (row : ∀ i, ∑ j, d i j = r)
    (S T : Finset I) : block d S T + block d S (univ \ T) = r*S.card := by
  have h : block d S univ = r*S.card := by simp [block,row,Nat.mul_comm]
  rw [← h]
  unfold block
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [add_comm, sum_sdiff (subset_univ T)]

theorem complement_block {d : I → I → ℕ} {r : ℕ} (row : ∀ i, ∑ j, d i j = r)
    (hs : ∀ i j, d i j = d j i) (S T : Finset I) :
    block d S T + r*Fintype.card I = block d (univ \ S) (univ \ T) + r*S.card + r*T.card := by
  have h := split_block row S T
  have k := split_block row (univ \ T) S
  have j := card_sdiff_of_subset (subset_univ T)
  have l : r*(univ \ T).card + r*T.card = r * Fintype.card I := by
    rw [← mul_add,j,card_univ,Nat.sub_add_cancel (card_le_univ T)]
  rw [block_swap hs (univ \ T) S, block_swap hs (univ \ T) (univ \ S)] at k
  omega

def near (x y : I) (S T : Finset I) (h M : ℕ) : ℕ :=
  if (S = {x} ∧ T = {x,y}) ∨ (T = {x} ∧ S = {x,y}) then h
  else if S = {x,y} ∧ T = {x,y} then 2*h else M

omit [Fintype I] in
theorem near_bound {d : I → I → ℕ} (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) {x y : I} (hne : x ≠ y)
    {h M : ℕ} (price : d x y ≤ h) {S T : Finset I} (base : block d S T ≤ M) :
    block d S T ≤ near x y S T h M := by
  have a : block d {x} {x,y} = d x y := by simp [block,hne,hz]
  have b : block d {x,y} {x,y} = 2*d x y := by simp [block,hne,hz,hs y x,two_mul]
  unfold near
  split
  · rename_i eq
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rwa [a]
    · rwa [block_swap hs,a]
  · split
    · rename_i eq
      rcases eq with ⟨rfl,rfl⟩
      rw [b]; omega
    · exact base

def limited (x y z w : I) (S T : Finset I) (hi lo : Bool) (r b M : ℕ) : ℕ :=
  let top := if hi then M else near x y S T (b-1) M
  let other := near z w (univ \ S) (univ \ T) (b-1) (M + r*Fintype.card I)
  if lo then top else min top (other + r*S.card + r*T.card - r*Fintype.card I)

theorem limited_ok {d : I → I → ℕ} {r b M : ℕ}
    (hs : ∀ i j, d i j = d j i) (hz : ∀ i, d i i = 0) (row : ∀ i, ∑ j, d i j = r)
    {x y z w : I} (xy : x ≠ y) (zw : z ≠ w)
    {hi lo : Bool} (h : hi = false → d x y < b) (l : lo = false → d z w < b)
    {S T : Finset I} (base : block d S T ≤ M) :
    block d S T ≤ limited x y z w S T hi lo r b M := by
  have a : block d S T ≤ (if hi then M else near x y S T (b-1) M) := by
    split
    · exact base
    · exact near_bound hs hz xy (by have := h (by simp_all);omega) base
  unfold limited
  dsimp only
  split
  · exact a
  · apply le_min a
    have eq := complement_block row hs S T
    have c : block d (univ \ S) (univ \ T) ≤ M + r*Fintype.card I := by omega
    have low := near_bound hs hz zw (h:=b-1) (by have := l (by simp_all);omega) c
    omega

variable {m : ℕ}
def initial (a : Rank m) : Finset (Rank m) := univ.filter (· ≤ a)

theorem prefix_block (d : Rank m → Rank m → ℕ) (σ : Equiv.Perm (Rank m)) (i j : Rank m) :
    block (fun x y => d (σ x) (σ y)) (initial i) (initial j) = prefixSum d σ i j := by
  simp only [prefixSum,initial,block,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ≤ i <;> simp [h]

def cap (x y z w : Rank m) (M : Rank m → Rank m → ℕ) (hi lo : Bool)
    (r b : ℕ) (i j : Rank m) : ℕ :=
  limited x y z w (initial i) (initial j) hi lo r b (M i j)

theorem cap_ok {d : Rank m → Rank m → ℕ} {M : Rank m → Rank m → ℕ}
    {σ : Equiv.Perm (Rank m)} {r b : ℕ} {x y z w : Rank m}
    (hs : ∀ i j, d i j = d j i) (hz : ∀ i, d i i = 0) (row : ∀ i, ∑ j, d i j = r)
    (xy : x ≠ y) (zw : z ≠ w) {hi lo : Bool}
    (h : hi = false → d (σ x) (σ y) < b) (l : lo = false → d (σ z) (σ w) < b)
    (price : ∀ i j, prefixSum d σ i j ≤ M i j) (i j : Rank m) :
    prefixSum d σ i j ≤ cap x y z w M hi lo r b i j := by
  rw [← prefix_block]
  apply limited_ok (fun a b => hs _ _) (fun a => hz _) _ xy zw h l
  · rw [prefix_block]; exact price i j
  · intro a
    exact (Equiv.sum_comp σ (d (σ a))).trans (row (σ a))

end Exact
