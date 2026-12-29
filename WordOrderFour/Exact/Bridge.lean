/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Weights

/-!
# Transfer of the integer tables to the normalized score

Both matrices are multiplied by 2m, with m one less than the number
of vertices. The final (constant) layer contributes zero.
-/
namespace Exact
open Finset LayerStability
variable {m : ℕ}

def pad (F : Fin m → Fin m → ℕ) (i j : Rank m) : ℕ :=
  if h : i.val < m then if k : j.val < m then F ⟨i.val,h⟩ ⟨j.val,k⟩ else 0 else 0

theorem remove_last (F : Fin m → Fin m → ℕ) (s : Rank m → ℝ) :
    square (gap s) (fun i j => (pad F i j:ℝ)) =
      square (properGap s) (fun i j => (F i j:ℝ)) := by
  unfold square properGap
  rw [Fin.sum_univ_castSucc]
  have e (i : Rank m) : pad F (Fin.last m) i = 0 := by simp [pad]
  simp only [e,Nat.cast_zero,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [pad,Fin.val_last,Fin.val_castSucc,i.isLt,dite_true,lt_self_iff_false,
      dite_false,Nat.cast_zero,mul_zero,add_zero]
  apply sum_congr rfl
  intro j _
  simp [j.isLt]

def scalePrice (m A B r : ℕ) (f x u v y : ℕ) : Prop :=
  f + 2*m*A*x + m*B*(u+v) ≤ (A+B)*2*r*y

def scaleMean (m r : ℕ) (k u v y : ℕ) : Prop :=
  k + m*(u+v) = 2*r*y

instance (m A B r f x u v y : ℕ) : Decidable (scalePrice m A B r f x u v y) := by
  unfold scalePrice
  infer_instance

instance (m r k u v y : ℕ) : Decidable (scaleMean m r k u v y) := by
  unfold scaleMean
  infer_instance

abbrev Table (m : ℕ) := Rank m → Rank m → ℕ

def eval (s : Rank m → ℝ) (x : Table m) : ℝ :=
  square (gap s) (fun i j => (x i j:ℝ))

theorem sumPrice {s : Rank m → ℝ} {A B r : ℕ} {f x u v y : Table m}
    (nonneg : ∀ i, 0 ≤ gap s i)
    (cost : ∀ i j, scalePrice m A B r (f i j) (x i j) (u i j) (v i j) (y i j)) :
    eval s f + 2*m*A*eval s x + m*(B:ℝ)*(eval s u+eval s v) ≤
    ((A:ℝ)+B)*2*r*eval s y := by
  unfold eval square
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have e : (f i j:ℝ) + 2*m*A*x i j + m*(B:ℝ)*((u i j:ℝ)+v i j) ≤
      ((A:ℝ)+B)*2*r*y i j := by
    have hw := cost i j
    unfold scalePrice at hw
    exact_mod_cast hw
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (nonneg i) (nonneg j))]

theorem sumMean {s : Rank m → ℝ} {r : ℕ} {k u v y : Table m}
    (cost : ∀ i j, scaleMean m r (k i j) (u i j) (v i j) (y i j)) :
    eval s k + m*(eval s u+eval s v) = 2*r*eval s y := by
  unfold eval square
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : (k i j:ℝ) + m*((u i j:ℝ)+v i j) = 2*r*(y i j:ℝ) := by
    have hw := cost i j
    unfold scaleMean at hw
    exact_mod_cast hw
  linarith only [congrArg (fun a => gap s i * gap s j * a) e]

theorem scalar_transfer {m A B r f k D L R u v Y ε : ℝ}
    (a : 0 < A) (n : 0 < m) (dom : L < R)
    (scale : R = (r/m)*Y) (exc : ε = (R-D)/(R-L)+ B/A)
    (cost : f + 2*m*A*D + m*B*(u+v) ≤ (A+B)*2*r*Y)
    (total : k + m*(u+v) = 2*r*Y) :
    f + B*(m*(u+v-2*L)) ≤ A*(2*m*(R-L))*ε ∧
    2*m*(R-L) = k + m*(u+v-2*L) := by
  have s : m*R = r*Y := by rw [scale]; field_simp
  have t : A*(2*m*(R-L))*ε = 2*m*(A*(R-D) + B*(R-L)) := by
    have hp := sub_pos.mpr dom
    rw [exc]
    field_simp

  rw [t]
  constructor
  · linarith only [cost,congrArg (fun x => (A+B)*2*x) s]
  · linarith only [total, s]

/-- The input L only needs to be dominated by both reference placements. -/
theorem complete {d : Table m} {p : Rank m → ℝ} {σ τ ρ : Equiv.Perm (Rank m)}
    {A B r a b : ℕ} {R L ε : ℝ} {U V : Finset (Fin m)} {F K : Fin m → Fin m → ℕ}
    (mpos : 0 < m) (apos : 0 < a) (bpos : 0 < b) (ap : 0 < A)
    (cb : (a:ℝ)/b ≤ (B:ℝ))
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ))
    (min : ∀ π : Equiv.Perm (Rank m), L ≤ realForm d (p ∘ π))
    (meanDef : R = (r:ℝ)/m * ((∑ i, p i)^2 - ∑ i, (p i)^2))
    (positive : L < R)
    (excess : ε = (R-realForm d p)/(R-L) + (B:ℝ)/A)
    (dis : Disjoint U V)
    (test : passes U V a b F K) (test' : passes V U a b F K)
    (cost : ∀ i j, scalePrice m A B r (pad F i j) (prefixSum d σ i j)
         (prefixSum d τ i j) (prefixSum d ρ i j) (prefixSum disc id i j))
    (total : ∀ i j, scaleMean m r (pad K i j)
         (prefixSum d τ i j) (prefixSum d ρ i j) (prefixSum disc id i j)) :
    p (σ 0) - p (σ (Fin.last m)) -
      max (mass (properGap (p ∘ σ)) U) (mass (properGap (p ∘ σ)) V) ≤
        (A:ℝ)/((a:ℝ)/b) * ε * (p (σ 0) - p (σ (Fin.last m))) := by
  let s := p ∘ σ
  have g := gap_pos hs (fun i => hp (σ i))
  have e := sumPrice g cost
  have h := sumMean (s:=p ∘ σ) total
  unfold eval at e h
  rw [remove_last,ranked,mean] at e
  rw [remove_last,mean] at h
  have ap' : 0 < (A:ℝ) := by exact_mod_cast ap
  have mp : 0 < (m:ℝ) := by exact_mod_cast mpos
  obtain ⟨price,den⟩ := scalar_transfer ap' mp positive meanDef excess e h
  have tpos : 0 < 2*(m:ℝ)*(R-L) := mul_pos (by positivity) (sub_pos.mpr positive)
  have hl := lower_reference d p σ τ L min
  have hr := lower_reference d p σ ρ L min
  have ht : ∀ i, 0 ≤ properGap s i := fun i => g i.castSucc
  have hz : 0 ≤ (m:ℝ) * (eval s (prefixSum d τ) + eval s (prefixSum d ρ) - 2*L) :=
    mul_nonneg mp.le (by unfold eval s; linarith only [hl,hr])
  have width : mass (properGap s) univ = p (σ 0) - p (σ (Fin.last m)) := span s
  rw [← width]
  rcases le_total (mass (properGap s) V) (mass (properGap s) U) with hu|hv
  · exact oriented test ht dis hu apos bpos cb hz tpos price den
  · rw [max_comm]
    exact oriented test' ht dis.symm hv apos bpos cb hz tpos price den

end Exact
