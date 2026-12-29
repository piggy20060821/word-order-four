/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Triples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp

/-!
# Expanding sorted weights in the prefix basis
-/
namespace Exact
open Finset LayerStability
abbrev Rank (m : ℕ) := Fin (m+1)
variable {m : ℕ}

def layer (a x : Rank m) : ℝ := if x ≤ a then 1 else 0

def gap (s : Rank m → ℝ) (i : Rank m) : ℝ :=
  s i - (if h : i.val < m then s ⟨i.val+1,by omega⟩ else 0)

@[simp] theorem gap_last (s : Rank m → ℝ) :
    gap s (Fin.last m) = s (Fin.last m) := by simp [gap]

@[simp] theorem gap_up (s : Rank m → ℝ) (i : Fin m) :
    gap s i.castSucc = s i.castSucc - s i.succ := by
  simp [gap,i.isLt,Fin.succ]

theorem gap_pos {s : Rank m → ℝ} (hs : Antitone s) (hz : ∀ i, 0 ≤ s i)
    (i : Rank m) : 0 ≤ gap s i := by
  unfold gap
  split
  · exact sub_nonneg.mpr (hs (by simp [Fin.le_def]))
  · simpa using hz i

theorem decompose_full (s : Rank m → ℝ) : mixture (gap s) layer = s := by
  ext k
  have split (a : Rank m) : gap s a * layer a k = s a * layer a k -
      ((if h : a.val < m then s ⟨a.val+1,by omega⟩ else 0) * layer a k) := by
    rw [gap,sub_mul]
  unfold mixture
  simp only [split,sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => s i * layer i k)]
  rw [Fin.sum_univ_castSucc (fun a => (if h : a.val < m then
    s ⟨a.val+1,by omega⟩ else 0) * layer a k)]
  have aux (i : Fin m) : (if h : (i.castSucc).val < m then
      s ⟨i.castSucc.val+1,by omega⟩ else 0) = s i.succ := by
    simp [i.isLt,Fin.succ]
  simp only [aux,Fin.val_last,lt_self_iff_false,dite_false,zero_mul,add_zero]
  have piece (i : Fin m) : s i.succ * layer i.succ k - s i.succ * layer i.castSucc k =
      if i.succ = k then s i.succ else 0 := by
    by_cases a : i.succ = k
    · subst k; simp [layer,Fin.le_def]
    · have e : k ≤ i.succ ↔ k ≤ i.castSucc := by
        simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc]
        simp only [Fin.ext_iff,Fin.val_succ] at a
        omega
      simp [layer,a,e]
  have z : s 0 * layer 0 k = if (0 : Rank m) = k then s 0 else 0 := by
    by_cases a : (0 : Rank m) = k
    · subst k; simp [layer]
    · simp [layer,Ne.symm a,a]
  rw [add_sub_assoc,← sum_sub_distrib]
  simp only [z,piece]
  rw [← Fin.sum_univ_succ (fun i => if i = k then s i else 0)]
  simp

def properGap (s : Rank m → ℝ) (i : Fin m) : ℝ := gap s i.castSucc

theorem span (s : Rank m → ℝ) :
    mass (properGap s) univ = s 0 - s (Fin.last m) := by
  have e := congrFun (decompose_full s) 0
  simp only [mixture, layer,Fin.zero_le,ite_true,mul_one] at e
  rw [Fin.sum_univ_castSucc,gap_last] at e
  exact eq_sub_of_add_eq e

def prefixSum (d : Rank m → Rank m → ℕ) (f : Rank m → Rank m) (a b : Rank m) : ℕ :=
  ∑ x, ∑ y, if x ≤ a ∧ y ≤ b then d (f x) (f y) else 0

def disc (x y : Rank m) : ℕ := if x = y then 0 else 1

def realForm (d : Rank m → Rank m → ℕ) (p : Rank m → ℝ) : ℝ :=
  square p (fun x y => (d x y : ℝ))

theorem lift_cost (d : Rank m → Rank m → ℕ) (f : Rank m → Rank m) (s : Rank m → ℝ) :
    square (gap s) (fun a b => (prefixSum d f a b:ℝ)) =
      realForm (fun i j => d (f i) (f j)) s := by
  have e : (fun a b => (prefixSum d f a b:ℝ)) =
      selfForm layer (fun i j => (d (f i) (f j):ℝ)) := by
    funext a b
    simp only [selfForm,prefixSum,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases x : i ≤ a <;> by_cases y : j ≤ b <;> simp [layer,x,y]
  rw [e,← bilinear,decompose_full]
  rfl

theorem ranked (d : Rank m → Rank m → ℕ) (σ : Equiv.Perm (Rank m)) (p : Rank m → ℝ) :
    square (gap (p ∘ σ)) (fun a b => (prefixSum d σ a b:ℝ)) = realForm d p := by
  rw [lift_cost]
  unfold realForm square
  calc
    _ = ∑ x, ∑ y, p (σ x) * p y * (d (σ x) y : ℝ) :=
       sum_congr rfl fun x _ => Equiv.sum_comp σ (fun y => p (σ x) * p y * (d (σ x) y : ℝ))
    _ = _ := Equiv.sum_comp σ (fun x => ∑ y, p x * p y * (d x y : ℝ))

theorem mean (p : Rank m → ℝ) (σ : Equiv.Perm (Rank m)) :
    square (gap (p ∘ σ)) (fun a b => (prefixSum disc id a b : ℝ)) =
    (∑ i, p i)^2 - ∑ i, (p i)^2 := by
  have de : realForm (disc (m:=m)) p = (∑ i, p i)^2 - ∑ i, (p i)^2 := by
    have ha (i : Rank m) : (∑ j, p i * p j * (disc i j : ℝ)) =
        (∑ j, p i * p j) - p i ^ 2 := by
      calc
        _ = ∑ j, (p i * p j - if j = i then p i * p j else 0) := by
          apply sum_congr rfl
          intro j _
          by_cases a : j = i
          · subst j; simp [disc]
          · simp [disc,a,Ne.symm a]
        _ = _ := by simp [sum_sub_distrib,pow_two]
    unfold realForm square
    simp_rw [ha]
    simp only [sum_sub_distrib,pow_two,sum_mul,mul_sum]
    congr 1
    exact sum_comm
  have di : prefixSum (disc (m:=m)) id = prefixSum disc σ := by
    ext a b
    simp [prefixSum,disc]
  rw [di,ranked,de]

theorem lower_reference (d : Rank m → Rank m → ℕ) (p : Rank m → ℝ)
    (σ τ : Equiv.Perm (Rank m)) (L : ℝ) (bound : ∀ u : Equiv.Perm (Rank m),
    L ≤ realForm d (p ∘ u)) :
    L ≤ square (gap (p ∘ σ)) (fun i j => (prefixSum d τ i j:ℝ)) := by
  have e := bound (τ.symm.trans σ)
  rw [← ranked d τ] at e
  have s : p ∘ (τ.symm.trans σ) ∘ τ = p ∘ σ := by ext i; simp
  simpa only [Function.comp_assoc,s] using e

end Exact
