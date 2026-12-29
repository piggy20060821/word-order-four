/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative concentration of nonconstant weight layers

The index set consists of the proper layers. The entries of E are the
actual nonnegative deficits. Off two disjoint squares they cost at
least γ. The argument makes no assumption on the sizes of the squares.
-/
namespace LayerStability
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
    {t : I → ℝ} {E : I → I → ℝ} {γ S : ℝ} {U V : Finset I}

def mass (t : I → ℝ) (U : Finset I) : ℝ := ∑ i ∈ U, t i

def energy (t : I → ℝ) (E : I → I → ℝ) : ℝ := ∑ i, t i * ∑ j, t j * E i j

private theorem row_price (i : I) (B : Finset I) (cap : ℝ)
    (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ E i j) (hg : 0 ≤ γ)
    (outside : ∀ j, j ∉ B → γ ≤ E i j) (lim : mass t B ≤ cap) :
    γ * (mass t univ - cap) ≤ ∑ j, t j * E i j := by
  have total : ∑ j ∈ univ \ B, t j = mass t univ - mass t B := by
    exact eq_sub_of_add_eq (sum_sdiff (subset_univ B))
  calc
    _ ≤ γ * (mass t univ - mass t B) := mul_le_mul_of_nonneg_left (sub_le_sub_left lim _) hg
    _ = ∑ j ∈ univ \ B, t j * γ := by rw [← total,← sum_mul,mul_comm]
    _ ≤ ∑ j ∈ univ \ B, t j * E i j :=
      sum_le_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (outside j (mem_sdiff.mp hj).2) (ht j))
    _ ≤ ∑ j, t j * E i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ mul_nonneg (ht j) (he j))

theorem concentration (ht : ∀ i, 0 ≤ t i) (he : ∀ i j, 0 ≤ E i j)
    (hg : 0 ≤ γ) (dis : Disjoint U V)
    (off : ∀ i j, ¬(i ∈ U ∧ j ∈ U) → ¬(i ∈ V ∧ j ∈ V) → γ ≤ E i j)
    (pay : energy t E ≤ S) :
    γ * mass t univ * (mass t univ - max (mass t U) (mass t V)) ≤ S := by
  let m := max (mass t U) (mass t V)
  have row (i : I) : γ * (mass t univ - m) ≤ ∑ j, t j * E i j := by
    by_cases h : i ∈ U
    · have notV := disjoint_left.mp dis h
      exact row_price i U m ht (he i) hg
        (fun j hj ↦ off i j (fun x ↦ hj x.2) (fun x ↦ notV x.1)) (le_max_left ..)
    exact row_price i V m ht (he i) hg
      (fun j hj ↦ off i j (fun x ↦ h x.1) (fun x ↦ hj x.2)) (le_max_right ..)
  calc
    _ = mass t univ * (γ * (mass t univ - m)) := by unfold m;ring
    _ = ∑ i, t i * (γ * (mass t univ - m)) := by rw [← sum_mul];rfl
    _ ≤ energy t E := sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (row i) (ht i))
    _ ≤ S := pay

theorem tight (ht : ∀ i, 0 ≤ t i) (he : ∀ i j, 0 ≤ E i j)
    (hg : 0 < γ) (dis : Disjoint U V)
    (off : ∀ i j, ¬(i ∈ U ∧ j ∈ U) → ¬(i ∈ V ∧ j ∈ V) → γ ≤ E i j)
    (pay : energy t E ≤ 0) (w : 0 < mass t univ) :
    mass t univ = mass t U ∨ mass t univ = mass t V := by
  have low (B : Finset I) : mass t B ≤ mass t univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ ht i)
  have h := concentration ht he hg.le dis off pay
  have eq : mass t univ ≤ max (mass t U) (mass t V) := by
    by_contra! bad
    exact (not_lt.mpr h) (mul_pos (mul_pos hg w) (sub_pos.mpr bad))
  rcases le_max_iff.mp eq with a|a
  · exact .inl (a.antisymm (low U))
  exact .inr (a.antisymm (low V))

/-- For any retained block, equalize its complementary weights at their midpoint. -/
theorem midpoint {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x-(a+b)/2| ≤ (b-a)/2 := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Radius estimate in the scaled deficit used in the article. -/
theorem radius {w m a b x : ℝ} (hw : 0 < w) (hg : 0 < γ)
    (cost : γ*w*(w-m) ≤ S) (span : b-a = w-m) (ha : a ≤ x) (hb : x ≤ b) :
    2*γ*w*|x-(a+b)/2| ≤ S := by
  have step := mul_le_mul_of_nonneg_left (midpoint ha hb) (mul_pos hg hw).le
  rw [span] at step
  linarith only [step,cost]

#print axioms concentration
#print axioms tight
#print axioms radius
end LayerStability
/- The cyclic identity used for the dimensionless stability estimate. -/
namespace LayerStability
open Finset
variable {I : Type*} [Fintype I]

def linear (t v : I → ℝ) : ℝ := ∑ i, t i * v i
def square (t : I → ℝ) (F : I → I → ℝ) : ℝ := ∑ i, ∑ j, t i * t j * F i j
def tri (t : I → ℝ) (f : I → I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, t i * t j * t k * f i j k
def cyclic (F : I → I → ℝ) (v : I → ℝ) (i j k : I) : ℝ :=
  F i j * v k + F j k * v i + F k i * v j

private theorem rotate (t : I → ℝ) (f : I → I → I → ℝ) :
    tri t (fun i j k ↦ f j k i) = tri t f := by
  unfold tri
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  ring

private theorem part (t v : I → ℝ) (F : I → I → ℝ) :
    tri t (fun i j k ↦ F i j * v k) = square t F * linear t v := by
  unfold tri square linear
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private theorem triple (t v : I → ℝ) (F : I → I → ℝ) :
    tri t (cyclic F v) = 3 * (square t F * linear t v) := by
  have a := rotate t (fun i j k ↦ F i j * v k)
  have b := rotate t (fun i j k ↦ F j k * v i)
  have c := part t v F
  have ex : tri t (cyclic F v) = tri t (fun i j k ↦ F i j * v k) +
      tri t (fun i j k ↦ F j k * v i) + tri t (fun i j k ↦ F k i * v j) := by
    simp only [tri,cyclic,mul_add,sum_add_distrib]
  rw [ex,b,a,c]
  ring

/-- A finite certificate on triples of rays controls every nonnegative combination. -/
theorem certificate {t w u : I → ℝ} {E K : I → I → ℝ} {c : ℝ}
    (ht : ∀ i, 0 ≤ t i) (h : ∀ i j k, c * cyclic K u i j k ≤ cyclic E w i j k) :
    c * square t K * linear t u ≤ square t E * linear t w := by
  have s : c * tri t (cyclic K u) ≤ tri t (cyclic E w) := by
    unfold tri
    simp only [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro k _
    have r := mul_le_mul_of_nonneg_left (h i j k)
      (mul_nonneg (mul_nonneg (ht i) (ht j)) (ht k))
    calc
      _ = t i * t j * t k * (c * cyclic K u i j k) := by ring
      _ ≤ _ := r
  rw [triple, triple] at s
  linarith only [s]

/-- Adding the excess over the true minimum preserves the normalized inequality. -/
theorem normalized {S T C K z c B d w : ℝ}
    (hw : 0 ≤ w) (hd : d ≤ w) (hc : 0 ≤ c) (bound : c ≤ B)
    (hz : 0 ≤ z) (price : C + B*z ≤ S) (den : T = K+z)
    (core : c*K*d ≤ C*w) : c*T*d ≤ S*w := by
  have first := mul_le_mul_of_nonneg_left hd (mul_nonneg hc hz)
  have second := mul_le_mul_of_nonneg_right bound (mul_nonneg hz hw)
  have third := mul_le_mul_of_nonneg_right price hw
  rw [den]
  linarith only [first,second,third,core]

#print axioms certificate
#print axioms normalized
end LayerStability
