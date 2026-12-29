/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Four

namespace Exact.Four
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open Finset LayerStability WordOrderFour
attribute [local irreducible] WordOrderFour.L

private theorem extremes (s : V → ℝ) (h l : Bool) :
    (s 0 - s 23) - mass (properGap (m:=23) s) (data.U h) =
        (if h then s 2 else s 1) - s 23 ∧
    (s 0 - s 23) - mass (properGap (m:=23) s) (data.V l) =
        s 0 - (if l then s 21 else s 22) := by
  have g (i : Fin 23) : properGap s i = s i.castSucc - s i.succ := gap_up s i
  constructor
  · cases h
    · change _ - mass _ {0} = s 1 - s 23
      rw [mass,sum_singleton,g]
      change (s 0 - s 23) - (s 0 - s 1) = _
      ring
    · change _ - mass _ {0,1} = s 2 - s 23
      rw [mass,sum_insert (by decide),sum_singleton,g,g]
      change (s 0 - s 23) - ((s 0 - s 1) + (s 1 - s 2)) = _
      ring
  · cases l
    · change _ - mass _ {22} = s 0 - s 22
      rw [mass,sum_singleton,g]
      change (s 0 - s 23) - (s 22 - s 23) = _
      ring
    · change _ - mass _ {22,21} = s 0 - s 21
      rw [mass,sum_insert (by decide),sum_singleton,g,g]
      change (s 0 - s 23) - ((s 22 - s 23) + (s 21 - s 22)) = _
      ring

/-- In any nonincreasing arrangement the residual range has one of the
four indicated upper bounds. Two exceptions must be reverses. -/
theorem sorted (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : L p < R p)
    (σ : Equiv.Perm V) (hs : Antitone (p ∘ σ)) :
    let s := p ∘ σ
    let b := 4 * (omega p + 66/49) * (s 0 - s 23)
    s 1 - s 23 ≤ b ∨ (σ 1 = reversed (σ 0) ∧ s 2 - s 23 ≤ b) ∨
      s 0 - s 22 ≤ b ∨ (σ 22 = reversed (σ 23) ∧ s 0 - s 21 ≤ b) := by
  let h := decide (σ 1 = reversed (σ 0))
  let l := decide (σ 22 = reversed (σ 23))
  have below (i j : V) (ij : i ≠ j) (hn : decide (σ j = reversed (σ i)) = false) :
      distN (σ i) (σ j) < 6 := by
    have e := (dist_bounds (σ.injective.ne ij)).2
    exact lt_of_le_of_ne e (fun t => of_decide_eq_false hn ((distance_six_iff _ _).mp t))
  have b := data.from_tables (by decide) (by decide) (by decide) (by decide)
    (by change ((49:ℕ):ℝ)/((4:ℕ):ℝ) ≤ ((66:ℕ):ℝ); norm_num) dist_symm
    dist_diag dist_rows (by decide) (by decide)
    refOrder.bijective enumeration (σ:=σ) (p:=p) (R:=R p) (L:=L p)
    (ε:=omega p + 66/49) hp hs (L_le p)
    (by change _ = ((72:ℕ):ℝ)/((23:ℕ):ℝ) * _; norm_num [R])
    hd (by change omega p + 66/49 = omega p + ((66:ℕ):ℝ)/((49:ℕ):ℝ);norm_num)
    (h:=h) (l:=l) (below 0 1 (by decide)) (below 23 22 (by decide)) (maximum σ)
  have c : (data.A:ℝ)/((data.a:ℝ)/data.q) = 4 := by
    change ((49:ℕ):ℝ)/(((49:ℕ):ℝ)/((4:ℕ):ℝ)) = 4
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
      let b := 4 * (omega p + 66/49) * (s 0 - s 23)
      s 1 - s 23 ≤ b ∨ (σ 1 = reversed (σ 0) ∧ s 2 - s 23 ≤ b) ∨
        s 0 - s 22 ≤ b ∨ (σ 22 = reversed (σ 23) ∧ s 0 - s 21 ≤ b) := by
  let σ := Tuple.sort (fun i => -(p i))
  have h : Antitone (p ∘ σ) := fun _ _ a =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) a)
  exact ⟨σ,h,sorted p hp hd σ h⟩

end Exact.Four
