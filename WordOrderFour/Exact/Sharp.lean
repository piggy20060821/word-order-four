/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Denominator
import WordOrderFour.Exact.FourCeiling
import WordOrderFour.Exact.Three

/-!
# The two sharp bounds for the denominator of the index

In each case the indicator of the orders in which constituent 0
precedes constituent 1 has unit range and realizes the stated value.
-/
namespace Exact
open Finset

namespace Three
theorem le_L (p : V → ℝ) (c : ℝ) (h : ∀ σ : Equiv.Perm V, c ≤ D (p ∘ σ)) :
    c ≤ L p := by
  unfold L
  apply Finset.le_min'
  intro y hy
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hy
  exact h σ

def witness : Finset V := univ.filter fun i => positions i 0 < positions i 1

theorem exact_witness : witness.card = 3 ∧ block distN witness witness = 8 := by decide

theorem ceiling : ∀ S : Finset V, 9*S.card*(S.card-1) ≤ 14 + 5*block distN S S := by
  native_decide

attribute [local irreducible] L

theorem denominator (p : V → ℝ) {a w : ℝ} (box : ∀ i, a ≤ p i ∧ p i ≤ a+w) :
    R p - L p ≤ (14/5)*w^2 := by
  have t := at_most (m:=5) (r:=9) (c:=14) (R:=R p) (L:=L p)
    (by decide) dist_symm dist_diag dist_rows ceiling p box
    (by norm_num [R]) (le_L p)
  simpa only [Nat.cast_ofNat] using t

def extremizer := binary witness (1:ℝ)

theorem sharp : (∀ i, extremizer i = 0 ∨ extremizer i = 1) ∧
      (∃ i, extremizer i = 0) ∧ (∃ i, extremizer i = 1) ∧
      R extremizer - L extremizer = 14/5 := by
  have b : ∀ i, extremizer i = 0 ∨ extremizer i = 1 := by
    intro i
    unfold extremizer binary
    split <;> simp
  have h : ∃ i, i ∉ witness := by native_decide
  have g : ∃ i, i ∈ witness := by native_decide
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨b,⟨i,by simp [extremizer,binary,hi]⟩,⟨j,by simp [extremizer,binary,hj]⟩,?_⟩
  have u := denominator extremizer (a:=0) (w:=1) (by
    intro k
    rcases b k with x|x <;> norm_num [x])
  have hit : 9*witness.card*(witness.card-1) = 14 + 5*block distN witness witness := by
    rw [exact_witness.1,exact_witness.2]
  have e := peak (m:=5) (r:=9) (c:=14) (R:=R extremizer) (by decide) witness hit
    (by rw [exact_witness.1]; decide) (by norm_num [R,extremizer])
  have l : L extremizer ≤ realForm distN (binary witness 1) := L_le extremizer (Equiv.refl _)
  norm_num at u e
  change R extremizer - L extremizer = _
  linarith only [e,u,l]

end Three

namespace Four
open WordOrderFour

attribute [local irreducible] L

theorem denominator (p : V → ℝ) {a w : ℝ} (box : ∀ i, a ≤ p i ∧ p i ≤ a+w) :
    R p - L p ≤ (1960/23)*w^2 := by
  have t := at_most (m:=23) (r:=72) (c:=1960) (R:=R p) (L:=L p)
    (by decide) dist_symm dist_diag dist_rows ceiling p box
    (by norm_num [R]) (le_L p)
  simpa only [Nat.cast_ofNat] using t

def extremizer := binary witness (1:ℝ)

theorem sharp : (∀ i, extremizer i = 0 ∨ extremizer i = 1) ∧
      (∃ i, extremizer i = 0) ∧ (∃ i, extremizer i = 1) ∧
      R extremizer - L extremizer = 1960/23 := by
  have b : ∀ i, extremizer i = 0 ∨ extremizer i = 1 := by
    intro i
    unfold extremizer binary
    split <;> simp
  have h : ∃ i, i ∉ witness := by native_decide
  have g : ∃ i, i ∈ witness := by native_decide
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨b,⟨i,by simp [extremizer,binary,hi]⟩,⟨j,by simp [extremizer,binary,hj]⟩,?_⟩
  have u := denominator extremizer (a:=0) (w:=1) (by
    intro k
    rcases b k with x|x <;> norm_num [x])
  have hit : 72*witness.card*(witness.card-1) = 1960 + 23*block distN witness witness := by
    rw [exact_witness.1,exact_witness.2]
  have e := peak (m:=23) (r:=72) (c:=1960) (R:=R extremizer) (by decide) witness hit
    (by rw [exact_witness.1]; decide) (by norm_num [R,extremizer])
  have l : L extremizer ≤ realForm distN (binary witness 1) := L_le extremizer (Equiv.refl _)
  norm_num at u e
  change R extremizer - L extremizer = _
  linarith only [e,u,l]

end Four
end Exact
