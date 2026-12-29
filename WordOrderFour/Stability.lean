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

/-!
## Passing from the listed rays to all nonnegative layer weights

The two blocks are disjoint. Orient them so that U has at least the
mass of V. In the case of zero U-mass all pair coefficients vanish.
-/
namespace LayerStability
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A linear combination of columns, with the generator index first. -/
def mixture (q : J → ℝ) (x : J → I → ℝ) (i : I) : ℝ := ∑ j, q j * x j i

variable [DecidableEq I]

abbrev Ray (U V : Finset I) := ↥(univ \ V) ⊕ (↥U × ↥V)

def basis (i k : I) : ℝ := if i = k then 1 else 0

def ray (U V : Finset I) : Ray U V → I → ℝ
  | .inl i => basis i.val
  | .inr (i,j) => fun k => basis i.val k + basis j.val k

omit [Fintype I] in
private theorem readout (s : Finset I) (f : I → ℝ) (k : I) :
    (∑ i : ↥s, f i.val * basis i.val k) = if k ∈ s then f k else 0 := by
  rw [sum_coe_sort s (fun i => f i * basis i k)]
  simp only [basis,mul_ite,mul_one,mul_zero,sum_ite_eq']

theorem decompose {U V : Finset I} {t : I → ℝ} (ht : ∀ i, 0 ≤ t i)
    (dis : Disjoint U V) (ord : mass t V ≤ mass t U) :
    ∃ q : Ray U V → ℝ, (∀ r, 0 ≤ q r) ∧ mixture q (ray U V) = t := by
  let a := mass t U
  let b := mass t V
  have ha : 0 ≤ a := sum_nonneg fun i _ => ht i
  let f (i j : I) := t i * t j / a
  let g (i : I) := t i - if i ∈ U then t i * (b/a) else 0
  let q : Ray U V → ℝ := Sum.elim (fun i => g i.val) (fun ij => f ij.1.val ij.2.val)
  refine ⟨q, ?_, ?_⟩
  · rintro (i | ⟨i,j⟩)
    · change 0 ≤ g i.val
      unfold g
      split
      · exact sub_nonneg.mpr (mul_le_of_le_one_right (ht _) (div_le_one_of_le₀ ord ha))
      · simp only [sub_zero]
        exact ht _
    · exact div_nonneg (mul_nonneg (ht i.val) (ht j.val)) ha
  have row (i : I) : ∑ j : ↥V, f i j.val = t i * (b/a) := by
    rw [sum_coe_sort V (f i)]
    simp only [f,div_eq_mul_inv,← sum_mul,← mul_sum]
    unfold b mass
    ring
  have col (j : ↥V) : ∑ i : ↥U, f i.val j.val = t j.val := by
    rw [sum_coe_sort U (fun i => f i j.val)]
    simp only [f,div_eq_mul_inv,← sum_mul]
    change a * t j.val * a⁻¹ = t j.val
    by_cases hz : a = 0
    · have hj : t j.val ≤ b := single_le_sum (fun i _ => ht i) j.property
      have van : t j.val = 0 := le_antisymm ((hj.trans ord).trans hz.le) (ht j.val)
      simp [van]
    · rw [mul_comm a, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  funext k
  unfold mixture
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ i : ↥(univ \ V), g i.val * basis i.val k) +
      (∑ i : ↥U, ∑ j : ↥V, f i.val j.val * (basis i.val k + basis j.val k)) = t k
  simp only [mul_add,sum_add_distrib]
  have h₁ : (∑ i : ↥U, ∑ j : ↥V, f i.val j.val * basis i.val k) =
      if k ∈ U then t k * (b/a) else 0 := by
    simp only [← sum_mul,row]
    exact readout U (fun i => t i * (b/a)) k
  have h₂ : (∑ i : ↥U, ∑ j : ↥V, f i.val j.val * basis j.val k) =
      if k ∈ V then t k else 0 := by
    rw [sum_comm]
    simp only [← sum_mul,col]
    exact readout V t k
  rw [readout (univ \ V) g k,h₁,h₂]
  by_cases hv : k ∈ V
  · have hu : k ∉ U := disjoint_left.mp dis.symm hv
    simp [hv,hu]
  · simp [hv,g]

#print axioms decompose
end LayerStability

namespace LayerStability
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem blend (q : J → ℝ) (x : J → I → ℝ) (v : I → ℝ) :
    linear (mixture q x) v = linear q (fun j => linear (x j) v) := by
  unfold linear mixture
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

def selfForm (x : J → I → ℝ) (F : I → I → ℝ) (r s : J) : ℝ :=
  ∑ i, ∑ j, x r i * x s j * F i j

private theorem bilinear (q : J → ℝ) (x : J → I → ℝ) (F : I → I → ℝ) :
    square (mixture q x) F = square q (selfForm x F) := by
  unfold square selfForm mixture
  simp only [sum_mul,mul_sum]
  rw [show (∑ i, ∑ j, ∑ s, ∑ r, q r * x r i * (q s * x s j) * F i j) =
      (∑ i, ∑ j, ∑ r, ∑ s, q r * x r i * (q s * x s j) * F i j) from
         sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))]
  rw [show (∑ i, ∑ j, ∑ r, ∑ s, q r * x r i * (q s * x s j) * F i j) =
      (∑ i, ∑ r, ∑ j, ∑ s, q r * x r i * (q s * x s j) * F i j) from
         sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [show (∑ i, ∑ j, ∑ s, q r * x r i * (q s * x s j) * F i j) =
     (∑ i, ∑ s, ∑ j, q r * x r i * (q s * x s j) * F i j) from
         sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable [DecidableEq I]

def outside (U : Finset I) (i : I) : ℝ := if i ∈ U then 0 else 1

private theorem outside_identity (U : Finset I) (t : I → ℝ) :
    linear t (outside U) = mass t univ - mass t U := by
  have eq : (∑ i ∈ univ \ U, t i) = mass t univ - mass t U :=
    eq_sub_of_add_eq (sum_sdiff (subset_univ U))
  rw [← eq,show univ \ U = univ.filter (· ∉ U) by ext; simp]
  simp [linear,outside,sum_filter]

/-- The finite inequalities suffice for the original layer vector, in either
orientation of the larger endpoint block, before the reassignment excess. -/
theorem all_layers {U V : Finset I} {t : I → ℝ} {F K : I → I → ℝ} {c : ℝ}
    (ht : ∀ i, 0 ≤ t i) (dis : Disjoint U V) (ord : mass t V ≤ mass t U)
    (h : ∀ i j k, c * cyclic (selfForm (ray U V) K)
       (fun r => linear (ray U V r) (outside U)) i j k ≤
       cyclic (selfForm (ray U V) F) (fun r => linear (ray U V r) (fun _ => 1)) i j k) :
    c * square t K * (mass t univ - mass t U) ≤ square t F * mass t univ := by
  obtain ⟨q,hq,hd⟩ := decompose ht dis ord
  have g := certificate hq h
  rw [← bilinear,← bilinear,← blend,← blend,hd,outside_identity] at g
  have em : linear t (fun _ => 1) = mass t univ := by simp [mass,linear]
  rwa [em] at g

/-- The dimensionless residual-range estimate. The hypotheses on the
two quadratic forms are the decomposition in Section 2, with T = R - L
and ε equal to the excess of the score over the endpoint. -/
theorem range_bound {U V : Finset I} {t : I → ℝ} {F K : I → I → ℝ} {c T z B A ε : ℝ}
    (ht : ∀ i, 0 ≤ t i) (dis : Disjoint U V) (ord : mass t V ≤ mass t U)
    (h : ∀ i j k, c * cyclic (selfForm (ray U V) K)
       (fun r => linear (ray U V r) (outside U)) i j k ≤
       cyclic (selfForm (ray U V) F) (fun r => linear (ray U V r) (fun _ => 1)) i j k)
    (cpos : 0 < c) (cb : c ≤ B) (hz : 0 ≤ z) (tpos : 0 < T)
    (price : square t F + B*z ≤ A*T*ε) (total : T = square t K + z) :
    mass t univ - max (mass t U) (mass t V) ≤ A/c * ε * mass t univ := by
  rw [max_eq_left ord]
  have h₁ : 0 ≤ mass t univ := sum_nonneg fun i _ => ht i
  have h₂ : 0 ≤ mass t U := sum_nonneg fun i _ => ht i
  have p := normalized h₁ (sub_le_self _ h₂) cpos.le cb hz price total
    (all_layers ht dis ord h)
  apply (mul_le_mul_iff_right₀ (mul_pos cpos tpos)).mp
  refine p.trans_eq ?_
  calc
    _ = c * (A/c) * T * ε * mass t univ := by rw [mul_div_cancel₀ A cpos.ne']
    _ = _ := by ring

#print axioms all_layers
#print axioms range_bound
end LayerStability
