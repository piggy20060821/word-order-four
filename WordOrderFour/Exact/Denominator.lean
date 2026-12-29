/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Affine
import WordOrderFour.Exact.Charge

namespace Exact
open Finset LayerStability
variable {m : ℕ}

/-- The form represents m times the difference from the mean. -/
def centered (d : Table m) (r : ℕ) (i j : Rank m) : ℝ :=
  (r:ℝ)*disc i j - m*(d i j:ℝ)

theorem sym_center {d : Table m} (r : ℕ) (sym : ∀ i j, d i j = d j i) (i j : Rank m) :
    centered d r i j = centered d r j i := by
  by_cases h : i = j
  · rw [h]
  · simp [centered,disc,h,Ne.symm h,sym i j]

theorem row_center {d : Table m} {r : ℕ} (row : ∀ i, ∑ j, d i j = r) (i : Rank m) :
    ∑ j, centered d r i j = 0 := by
  have a : (∑ j, (disc i j:ℝ)) = m := by
    have e (j : Rank m) : (disc i j:ℝ) = 1 - if j = i then 1 else 0 := by
      by_cases h : j = i <;> simp [disc,h,Ne.symm]
    simp only [e,sum_sub_distrib]
    simp [Rank]
  have b : (∑ j, (d i j:ℝ)) = (r:ℝ) := by rw [← Nat.cast_sum,row]
  unfold centered
  rw [sum_sub_distrib,← mul_sum,← mul_sum,a,b]
  ring

theorem form_value {d : Table m} (r : ℕ) (p : Rank m → ℝ) :
    square p (centered d r) =
      (r:ℝ)*((∑ i,p i)^2-∑ i,(p i)^2) - m*realForm d p := by
  have h := mean p (Equiv.refl _)
  rw [lift_cost] at h
  change realForm disc p = _ at h
  rw [← h]
  unfold realForm square centered
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def binary (S : Finset (Rank m)) (w : ℝ) (i : Rank m) : ℝ := if i ∈ S then w else 0

theorem corner_value (d : Table m) (r : ℕ) (S : Finset (Rank m)) (w : ℝ) :
    square (binary S w) (centered d r) =
      ((r:ℝ)*((S.card:ℝ)^2-S.card) - m*(block d S S:ℝ))*w^2 := by
  have single : (∑ i, binary S w i) = (S.card:ℝ) * w := by
    simp [binary]
  have sq : (∑ i, binary S w i ^ 2) = (S.card:ℝ)*w^2 := by
    simp [binary,ite_pow]
  have double : realForm d (binary S w) = (block d S S:ℝ)*w^2 := by
    simp only [realForm,square,block,Nat.cast_sum,sum_mul]
    have h : S = univ.filter (· ∈ S) := by simp
    conv_rhs => lhs; rw [h]
    simp only [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi,ite_true]
      conv_rhs => lhs; rw [h]
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [binary,hi,hj]
      ring
    · simp [binary,hi]
  rw [form_value,single,sq,double]
  ring

theorem upper_corner {d : Table m} {r c : ℕ} {S : Finset (Rank m)}
    (claim : r*S.card*(S.card-1) ≤ c + m*block d S S) (w : ℝ) :
    square (binary S w) (centered d r) ≤ (c:ℝ)*w^2 := by
  rw [corner_value]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : r*S.card*S.card ≤ c + m*block d S S + r*S.card := by
    by_cases h : S.card = 0
    · simp [h]
    have e := Nat.sub_add_cancel (show 1 ≤ S.card by omega)
    calc
      _ = r*S.card*((S.card-1)+1) := by rw [e]
      _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_right claim _
  have k : (r:ℝ)*S.card*S.card ≤ c + (m:ℝ)*↑(block d S S) + (r:ℝ)*S.card := by
    exact_mod_cast h
  linarith only [k]

theorem upper_box {d : Table m} {r c : ℕ}
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0) (row : ∀ i, ∑ j, d i j = r)
    (cert : ∀ S : Finset (Rank m), r*S.card*(S.card-1) ≤ c + m*block d S S)
    (p : Rank m → ℝ) {a w : ℝ} (box : ∀ i, a ≤ p i ∧ p i ≤ a+w) :
    square p (centered d r) ≤ (c:ℝ)*w^2 := by
  let u (i : Rank m) := p i + (-a)
  have b : ∀ i, 0 ≤ u i ∧ u i ≤ w := by
    intro i
    unfold u
    constructor <;> linarith [(box i).1,(box i).2]
  have g := sym_center r sym
  have z : ∀ i, centered d r i i = 0 := by simp [centered,diag,disc]
  obtain ⟨q,e,_,gain⟩ := corners g z u w b univ
  let S := univ.filter (fun i => q i = w)
  have eq : q = binary S w := by
    funext i
    rcases e i (mem_univ i) with h|h
    · by_cases hw : w = 0 <;> simp [binary,S,h,hw,eq_comm]
    · simp [binary,S,h]
  rw [← invariant g (row_center row) p (-a)]
  rw [eq] at gain
  exact gain.trans (upper_corner (cert S) w)

theorem at_most {d : Table m} {r c : ℕ} (pos : 0 < m)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0) (row : ∀ i, ∑ j, d i j = r)
    (cert : ∀ S : Finset (Rank m), r*S.card*(S.card-1) ≤ c + m*block d S S)
    (p : Rank m → ℝ) {a w R L : ℝ} (box : ∀ i, a ≤ p i ∧ p i ≤ a+w)
    (meanDef : R = (r:ℝ)/m * ((∑ i, p i)^2 - ∑ i, (p i)^2))
    (least : ∀ t, (∀ σ : Equiv.Perm (Rank m), t ≤ realForm d (p ∘ σ)) → t ≤ L) :
    R-L ≤ (c:ℝ)/m * w^2 := by
  apply sub_le_comm.mp
  apply least
  intro σ
  have t := upper_box sym diag row cert (p ∘ σ) (fun i => box (σ i))
  rw [form_value] at t
  have e₁ : (∑ i, (p ∘ σ) i) = ∑ i, p i := Equiv.sum_comp σ p
  have e₂ : (∑ i, ((p ∘ σ) i)^2) = ∑ i, (p i)^2 := Equiv.sum_comp σ (fun i => (p i)^2)
  rw [e₁,e₂] at t
  have hn : 0 < (m:ℝ) := by exact_mod_cast pos
  rw [meanDef]
  field_simp
  linarith only [t]

theorem peak {d : Table m} {r c : ℕ} (pos : 0 < m) (S : Finset (Rank m))
    (hit : r*S.card*(S.card-1) = c + m*block d S S) (big : 1 ≤ S.card)
    {R : ℝ} (meanDef : R = (r:ℝ)/m *
        ((∑ i, binary S 1 i)^2 - ∑ i, (binary S 1 i)^2)) :
    R - realForm d (binary S 1) = (c:ℝ)/m := by
  have h : (r:ℝ)*S.card*((S.card:ℝ)-1) = c + (m:ℝ)*↑(block d S S) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub big]
    exact_mod_cast hit
  have g := corner_value d r S 1
  rw [form_value,one_pow,mul_one] at g
  have hn : 0 < (m:ℝ) := by exact_mod_cast pos
  rw [meanDef]
  field_simp
  linarith only [g,h]

end Exact
