/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Stability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer checks for the stability lemma

Ray indices are precisely the singletons outside the smaller block and
the ordered pairs with one point in each block. The finite test uses
only integer addition, multiplication and comparison.
-/
namespace Exact
open LayerStability Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def applyRay (U V : Finset I) (f : I → ℕ) : Ray U V → ℕ
  | .inl i => f i.val
  | .inr (i,j) => f i.val + f j.val

def gram (U V : Finset I) (F : I → I → ℕ) (r s : Ray U V) : ℕ :=
  applyRay U V (fun i => applyRay U V (F i) s) r

def intCyclic (U V : Finset I) (F : I → I → ℕ) (v : I → ℕ) (i j k : Ray U V) : ℕ :=
  gram U V F i j * applyRay U V v k + gram U V F j k * applyRay U V v i +
    gram U V F k i * applyRay U V v j

def passes (U V : Finset I) (p q : ℕ) (F K : I → I → ℕ) : Prop :=
  ∀ i j k : Ray U V, p * intCyclic U V K (fun a => if a ∈ U then 0 else 1) i j k ≤
     q * intCyclic U V F (fun _ => 1) i j k

instance (U V : Finset I) (p q : ℕ) (F K : I → I → ℕ) :
    Decidable (passes U V p q F K) := by
  unfold passes
  infer_instance

theorem eval_ray (U V : Finset I) (f : I → ℕ) (r : Ray U V) :
    (applyRay U V f r : ℝ) = linear (ray U V r) (fun i => (f i : ℝ)) := by
  rcases r with i|⟨i,j⟩
  · simp [applyRay,linear,ray,basis]
  · simp [applyRay,linear,ray,basis,add_mul,sum_add_distrib]

theorem eval_gram (U V : Finset I) (F : I → I → ℕ) (r s : Ray U V) :
    (gram U V F r s : ℝ) = selfForm (ray U V) (fun i j => (F i j : ℝ)) r s := by
  unfold gram
  rw [eval_ray]
  simp only [eval_ray,linear,selfForm,mul_sum,mul_assoc]

theorem eval_cyclic (U V : Finset I) (F : I → I → ℕ) (v : I → ℕ) (i j k : Ray U V) :
    (intCyclic U V F v i j k : ℝ) = cyclic (selfForm (ray U V) (fun a b => (F a b : ℝ)))
      (fun r => linear (ray U V r) (fun a => (v a : ℝ))) i j k := by
  simp only [intCyclic,Nat.cast_add,Nat.cast_mul,eval_gram,eval_ray,cyclic]

theorem oriented {U V : Finset I} {p q : ℕ} {F K : I → I → ℕ} {t : I → ℝ}
    {T z B A ε : ℝ} (test : passes U V p q F K)
    (ht : ∀ i, 0 ≤ t i) (dis : Disjoint U V) (ord : mass t V ≤ mass t U)
    (hp : 0 < p) (hq : 0 < q) (cb : (p:ℝ)/q ≤ B) (hz : 0 ≤ z) (tpos : 0 < T)
    (price : square t (fun a b => (F a b:ℝ)) + B*z ≤ A*T*ε)
    (total : T = square t (fun a b => (K a b:ℝ)) + z) :
    mass t univ - max (mass t U) (mass t V) ≤ A/((p:ℝ)/q) * ε * mass t univ := by
  refine range_bound ht dis ord ?_ (by positivity) cb hz tpos price total
  intro i j k
  have a : (p:ℝ) * ↑(intCyclic U V K (fun i => if i ∈ U then 0 else 1) i j k) ≤
      (q:ℝ) * ↑(intCyclic U V F (fun _ => 1) i j k) := by
    exact_mod_cast test i j k
  rw [eval_cyclic,eval_cyclic] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < q),mul_comm _ (q:ℝ)]
  have h : (fun i => ((if i ∈ U then 0 else 1 : ℕ) : ℝ)) = outside U := by
    ext i
    by_cases hi : i ∈ U <;> simp [outside,hi]
  rw [h] at a
  simpa only [Nat.cast_one] using a

end Exact
