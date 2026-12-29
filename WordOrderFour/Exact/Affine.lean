/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Bridge

/-! A quadratic form with zero diagonal attains its maximum
on any closed box at a corner. -/
namespace Exact
open Finset LayerStability
variable {I : Type*} [Fintype I] {K : I → I → ℝ}

theorem add_form (sym : ∀ i j, K i j = K j i) (p u : I → ℝ) (a : ℝ) :
    square (fun i => p i+a*u i) K = square p K +
      2*a*(∑ i, p i*∑ j, u j*K i j) + a^2*square u K := by
  have e : (∑ i, ∑ j, u i*p j*K i j) = ∑ i, ∑ j, p i*u j*K i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym j i,mul_comm (u j)]
  have r : square (fun i => p i+a*u i) K =
      square p K + a*(∑ i, ∑ j, u i*p j*K i j) +
      a*(∑ i, ∑ j, p i*u j*K i j) + a^2*square u K := by
    unfold square
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h : (∑ i, p i*∑ j, u j*K i j) = ∑ i, ∑ j, p i*u j*K i j := by
    simp only [mul_sum,mul_assoc]
  rw [r,e,h]
  ring

theorem invariant (sym : ∀ i j, K i j = K j i) (row : ∀ i, ∑ j, K i j = 0)
    (p : I → ℝ) (a : ℝ) :
    square (fun i => p i+a) K = square p K := by
  have one : square (fun _ => 1) K = 0 := by simp [square,row]
  simpa [row,one] using add_form sym p (fun _ => 1) a

variable [DecidableEq I]

theorem push (sym : ∀ i j, K i j = K j i) (diag : ∀ i, K i i = 0)
    (p : I → ℝ) (x : I) (w : ℝ) (lo : 0 ≤ p x) (hi : p x ≤ w) :
    ∃ q : I → ℝ, (q x = 0 ∨ q x = w) ∧
      (∀ i, i ≠ x → q i = p i) ∧ square p K ≤ square q K := by
  let u := basis x
  have one : square u K = 0 := by simp [square,u,basis,diag]
  let C := ∑ i, p i*∑ j, u j*K i j
  let a := if 0 ≤ C then w-p x else -p x
  refine ⟨fun i => p i+a*u i,?_,?_,?_⟩
  · by_cases h : 0 ≤ C <;> simp [a,h,u,basis]
  · intro i ne
    simp [u,basis,Ne.symm ne]
  · rw [add_form sym,one,mul_zero,add_zero]
    apply le_add_of_nonneg_right
    change 0 ≤ 2*a*C
    unfold a
    split
    · rename_i h
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hi)) h
    · rename_i h
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr lo)) (le_of_not_ge h)

theorem corners (sym : ∀ i j, K i j = K j i) (diag : ∀ i, K i i = 0)
    (p : I → ℝ) (w : ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ w) (S : Finset I) :
    ∃ q : I → ℝ, (∀ i ∈ S, q i = 0 ∨ q i = w) ∧
      (∀ i ∉ S, q i = p i) ∧ square p K ≤ square q K := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,by simp,fun _ _ => rfl,le_rfl⟩
  | @insert x S hx ih =>
    obtain ⟨r,ends,rest,gain⟩ := ih
    have b := box x
    rw [← rest x hx] at b
    obtain ⟨q,a,c,d⟩ := push sym diag r x w b.1 b.2
    refine ⟨q,?_,?_,gain.trans d⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact a
      · rw [c i (fun e => hx (e ▸ h))]
        exact ends i h
    · intro i n
      rw [c i (fun e => n (mem_insert.mpr (.inl e)))]
      exact rest i (fun h => n (mem_insert.mpr (.inr h)))

end Exact
