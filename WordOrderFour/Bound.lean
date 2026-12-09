import WordOrderFour.Layers
import WordOrderFour.Perturbation
import Mathlib.Data.Fin.Tuple.Sort

namespace WordOrderFour

open scoped BigOperators

noncomputable section

set_option maxRecDepth 8192

private def mark (x a : V) : ℝ := if x ≤ a then 1 else 0

/-- The differences of consecutive ranked weights, including the smallest weight. -/
private def gaps (s : V → ℝ) (a : V) : ℝ :=
  if h : a.val + 1 < 24 then s a - s ⟨a.val + 1, h⟩ else s a

private lemma gaps_nonneg (s : V → ℝ) (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    ∀ a, 0 ≤ gaps s a := by
  intro a
  unfold gaps
  split
  · apply sub_nonneg.mpr (hs _)
    exact Fin.le_iff_val_le_val.mpr (Nat.le_succ _)
  · exact h₀ _

set_option maxHeartbeats 4000000 in
private lemma gaps_sum (s : V → ℝ) (x : V) :
    s x = ∑ a, gaps s a * mark x a := by
  fin_cases x <;> norm_num [gaps, mark, Fin.sum_univ_succ] <;> ring

private def form (s : V → ℝ) (k : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, s x * s y * k x y

private def layer (k : V → V → ℝ) (a b : V) : ℝ :=
  ∑ x, ∑ y, mark x a * mark y b * k x y

private lemma exchange (f : V → V → V → V → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  calc
    _ = ∑ x, ∑ a, ∑ y, ∑ b, f x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ y, ∑ b, f x y a b := Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ y, f x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand both arguments of the quadratic form in indicators of nested rank prefixes. -/
private lemma expand_form (s : V → ℝ) (k : V → V → ℝ) :
    form s k = ∑ a, ∑ b, (gaps s a * gaps s b) * layer k a b := by
  unfold form
  calc
    _ = ∑ x, ∑ y, ∑ a, ∑ b,
        (gaps s a * gaps s b) * (mark x a * mark y b * k x y) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      conv_lhs => rw [gaps_sum s x]
      conv_lhs => rw [gaps_sum s y]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, ∑ x, ∑ y,
        (gaps s a * gaps s b) * (mark x a * mark y b * k x y) := exchange _
    _ = _ := by simp only [layer, Finset.mul_sum]

private def rankDist (σ : Equiv.Perm V) (x y : V) : ℝ :=
  distN (σ x) (σ y)

private def distinctWeight (x y : V) : ℝ := if x = y then 0 else 1

private lemma layer_dist (σ : Equiv.Perm V) (a b : V) :
    layer (rankDist σ) a b = (costN σ a b : ℝ) := by
  simp only [layer, costFrom, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x ≤ a <;> by_cases h' : y ≤ b <;> simp [mark, rankDist, h, h']

private lemma layer_distinct (a b : V) :
    layer distinctWeight a b = (offN a b : ℝ) := by
  simp only [layer, offN, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x ≤ a <;> by_cases h' : y ≤ b <;> by_cases he : x = y <;>
    simp [mark, distinctWeight, *]

private lemma ranked_actual (p : V → ℝ) (σ : Equiv.Perm V) :
    D p = form (p ∘ σ) (rankDist σ) := by
  symm
  calc
    _ = ∑ x, ∑ y, p (σ x) * p y * (distN (σ x) y : ℝ) :=
      Finset.sum_congr rfl fun x _ => Equiv.sum_comp σ (fun y => p (σ x) * p y * (distN (σ x) y : ℝ))
    _ = D p := Equiv.sum_comp σ (fun x => ∑ y, p x * p y * (distN x y : ℝ))

private lemma form_distinct (q : V → ℝ) :
    form q distinctWeight = (∑ x, q x)^2 - ∑ x, (q x)^2 := by
  classical
  have hr (x : V) :
      (∑ y, q x * q y * distinctWeight x y) = (∑ y, q x * q y) - q x * q x := by
    calc
      _ = ∑ y, (q x * q y - if x = y then q x * q y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : x = y <;> simp [distinctWeight, h]
      _ = _ := by simp [Finset.sum_sub_distrib]
  unfold form
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum, pow_two]

private lemma ranked_bound (s : V → ℝ) (σ : Equiv.Perm V)
    (hs : Antitone s) (h₀ : ∀ i, 0 ≤ s i) :
    49 * form s (rankDist σ) + 66 * form s (rankDist refOrder) ≤ 360 * form s distinctWeight := by
  simp_rw [expand_form, layer_dist, layer_distinct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have h : 49 * (costN σ a b : ℝ) + 66 * (costN refOrder a b : ℝ) ≤ 360 * (offN a b : ℝ) := by
    exact_mod_cast layer_bound σ a b
  have hp := mul_nonneg (gaps_nonneg s hs h₀ a) (gaps_nonneg s hs h₀ b)
  nlinarith only [mul_le_mul_of_nonneg_left h hp]

/-- Sharp denominator-free inequality on the 24-vertex adjacent-swap graph. -/
theorem core_bound (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    49 * D p + 66 * L p ≤ 115 * R p := by
  classical
  let σ := Tuple.sort (fun i => -(p i))
  let s := p ∘ σ
  have hs : Antitone s := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) hij)
  have h₀ (i : V) : 0 ≤ s i := hp (σ i)
  have hL : L p ≤ form s (rankDist refOrder) := by
    let τ := refOrder.symm.trans σ
    refine (L_le p τ).trans_eq ?_
    rw [ranked_actual (p ∘ τ) refOrder]
    congr 1
    ext i
    simp [τ, s, Function.comp_def, -refOrder_apply]
  have hR : 360 * form s distinctWeight = 115 * R p := by
    rw [form_distinct]
    have hsum : (∑ i, s i) = ∑ i, p i := Equiv.sum_comp σ p
    have hsq : (∑ i, s i ^ 2) = ∑ i, p i ^ 2 := Equiv.sum_comp σ (fun i => p i ^ 2)
    rw [hsum, hsq, R]
    ring
  calc
    _ ≤ 49 * form s (rankDist σ) + 66 * form s (rankDist refOrder) := by
      rw [ranked_actual p σ]
      exact add_le_add (le_refl (49 * form s (rankDist σ)))
        (mul_le_mul_of_nonneg_left hL (by norm_num : 0 ≤ (66 : ℝ)))
    _ ≤ 360 * form s distinctWeight := ranked_bound s σ hs h₀
    _ = _ := hR


private lemma constrained_sum (s : V → ℝ) (T : Finset V)
    (hz : ∀ a ∉ T, gaps s a = 0) (i : V) :
    s i = ∑ a ∈ T, gaps s a * mark i a := by
  rw [gaps_sum s i]
  symm
  apply Finset.sum_subset (Finset.subset_univ T)
  intro a _ ha
  simp [hz a ha]

private lemma high_profile (s : V → ℝ)
    (hz : ∀ a, a.val > 1 → a ≠ 23 → gaps s a = 0) :
    s = perturb (gaps s 23) (gaps s 0 + gaps s 1) (gaps s 1) 0 1 := by
  funext i
  have hh := constrained_sum s ({0, 1, 23} : Finset V) (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    apply hz a _ ha.2.2
    have h₀ := ha.1
    have h₁ := ha.2.1
    simp only [Fin.ext_iff] at h₀ h₁
    change a.val ≠ 0 at h₀
    change a.val ≠ 1 at h₁
    omega) i
  rw [Finset.sum_insert (by decide : (0 : V) ∉ ({1, 23} : Finset V)),
    Finset.sum_insert (by decide : (1 : V) ∉ ({23} : Finset V)), Finset.sum_singleton] at hh
  have h23 : i ≤ 23 := Fin.le_iff_val_le_val.mpr (by omega)
  by_cases h0 : i = 0
  · subst i
    simpa [mark, perturb, spike, add_comm, add_left_comm, add_assoc] using hh
  · by_cases h1 : i = 1
    · subst i
      simpa [mark, perturb, spike, add_comm] using hh
    · have h0' := h0
      have h1' := h1
      simp only [Fin.ext_iff] at h0' h1'
      have hn0 : ¬ i ≤ 0 := by simpa [Fin.le_iff_val_le_val] using h0'
      have hn1 : ¬ i ≤ 1 := by
        intro ht
        change i.val ≤ 1 at ht
        change i.val ≠ 0 at h0'
        change i.val ≠ 1 at h1'
        omega
      simpa [mark, perturb, spike, h0, h1, hn0, hn1, h23] using hh

private lemma low_profile (s : V → ℝ)
    (hz : ∀ a, a.val < 21 → gaps s a = 0) :
    s = perturb (gaps s 21 + gaps s 22 + gaps s 23) (-gaps s 21)
      (-(gaps s 21 + gaps s 22)) 22 23 := by
  funext i
  have hh := constrained_sum s ({21, 22, 23} : Finset V) (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at ha
    apply hz
    have h21 := ha.1
    have h22 := ha.2.1
    have h23 := ha.2.2
    change a.val ≠ 21 at h21
    change a.val ≠ 22 at h22
    change a.val ≠ 23 at h23
    omega) i
  rw [Finset.sum_insert (by decide : (21 : V) ∉ ({22, 23} : Finset V)),
    Finset.sum_insert (by decide : (22 : V) ∉ ({23} : Finset V)), Finset.sum_singleton] at hh
  have h23 : i ≤ 23 := Fin.le_iff_val_le_val.mpr (by omega)
  by_cases h22 : i = 22
  · subst i
    simp [mark, perturb, spike] at hh ⊢
    linarith only [hh]
  · by_cases he23 : i = 23
    · subst i
      simp [mark, perturb, spike] at hh ⊢
      linarith only [hh]
    · have h22' := h22
      have h23' := he23
      simp only [Fin.ext_iff] at h22' h23'
      change i.val ≠ 22 at h22'
      change i.val ≠ 23 at h23'
      have h21 : i ≤ 21 := Fin.le_iff_val_le_val.mpr (by omega)
      have hle22 : i ≤ 22 := h21.trans (by decide)
      simpa [mark, perturb, spike, h22, he23, h21, hle22, h23, add_assoc] using hh

private lemma active_layers (s : V → ℝ) (σ : Equiv.Perm V)
    (h₀ : ∀ a, 0 ≤ gaps s a)
    (he : 49 * form s (rankDist σ) + 66 * form s (rankDist refOrder) =
      360 * form s distinctWeight) (a b : V)
    (ha : 0 < gaps s a) (hb : 0 < gaps s b) : zeroAllowed a b := by
  let t : V → V → ℝ := fun i j =>
    (gaps s i * gaps s j) *
      (360 * (offN i j : ℝ) - (49 * (costN σ i j : ℝ) + 66 * (costN refOrder i j : ℝ)))
  have hnonneg (i j : V) : 0 ≤ t i j := by
    have hc : 49 * (costN σ i j : ℝ) + 66 * (costN refOrder i j : ℝ) ≤ 360 * (offN i j : ℝ) := by
      exact_mod_cast layer_bound σ i j
    exact mul_nonneg (mul_nonneg (h₀ i) (h₀ j)) (sub_nonneg.mpr hc)
  have hsum : (∑ i, ∑ j, t i j) = 0 := by
    calc
      _ = ∑ i, ∑ j, (360 * ((gaps s i * gaps s j) * (offN i j : ℝ)) -
          (49 * ((gaps s i * gaps s j) * (costN σ i j : ℝ)) +
           66 * ((gaps s i * gaps s j) * (costN refOrder i j : ℝ)))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        unfold t
        ring
      _ = 360 * form s distinctWeight -
          (49 * form s (rankDist σ) + 66 * form s (rankDist refOrder)) := by
        simp only [expand_form, layer_dist, layer_distinct, Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr he.symm
  by_contra hcontra
  have hc : 49 * (costN σ a b : ℝ) + 66 * (costN refOrder a b : ℝ) < 360 * (offN a b : ℝ) := by
    exact_mod_cast (coefficient σ a b).2 hcontra
  have hpos : 0 < t a b := mul_pos (mul_pos ha hb) (sub_pos.mpr hc)
  have hle₁ : t a b ≤ ∑ j, t a j :=
    Finset.single_le_sum (f := t a) (fun j _ => hnonneg a j) (Finset.mem_univ b)
  have hle₂ : (∑ j, t a j) ≤ ∑ i, ∑ j, t i j :=
    Finset.single_le_sum (f := fun i => ∑ j, t i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ a)
  linarith only [hsum, hpos, hle₁, hle₂]

/-- A tight bound forces a constant background and two deviations of weakly equal sign. -/
theorem tight_profile (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (heq : 49 * D p + 66 * L p = 115 * R p) :
    ∃ c x y : ℝ, ∃ a b : V, a ≠ b ∧ 0 ≤ x*y ∧ p = perturb c x y a b := by
  classical
  let σ := Tuple.sort (fun i => -(p i))
  let s := p ∘ σ
  have hs : Antitone s := fun i j h =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(p i)) h)
  have h₀ (i : V) : 0 ≤ s i := hp (σ i)
  have hgap := gaps_nonneg s hs h₀
  have hL : L p ≤ form s (rankDist refOrder) := by
    let τ := refOrder.symm.trans σ
    refine (L_le p τ).trans_eq ?_
    rw [ranked_actual (p ∘ τ) refOrder]
    congr 1
    ext i
    simp [τ, s, Function.comp_def, -refOrder_apply]
  have hR : 360 * form s distinctWeight = 115 * R p := by
    rw [form_distinct]
    have hs' : (∑ i, s i) = ∑ i, p i := Equiv.sum_comp σ p
    have hsq : (∑ i, s i ^ 2) = ∑ i, p i ^ 2 := Equiv.sum_comp σ (fun i => p i ^ 2)
    rw [hs', hsq, R]
    ring
  have htight : 49 * form s (rankDist σ) + 66 * form s (rankDist refOrder) =
      360 * form s distinctWeight := by
    have hh := ranked_bound s σ hs h₀
    have hD : D p = form s (rankDist σ) := ranked_actual p σ
    exact le_antisymm hh (by linarith only [heq, hL, hD, hR])
  have active := active_layers s σ hgap htight
  have transfer (c x y : ℝ) (a b : V) (hn : a ≠ b) (hxy : 0 ≤ x*y)
      (hform : s = perturb c x y a b) :
      ∃ c x y : ℝ, ∃ a b : V, a ≠ b ∧ 0 ≤ x*y ∧ p = perturb c x y a b := by
    refine ⟨c, x, y, σ a, σ b, σ.injective.ne hn, hxy, ?_⟩
    have hh := congrArg (fun q : V → ℝ => q ∘ σ.symm) hform
    rw [perturb_comp] at hh
    simpa [s, Function.comp_def] using hh
  by_cases h : ∃ a : V, a ≠ 23 ∧ 21 ≤ a.val ∧ 0 < gaps s a
  · obtain ⟨a, ha, hlarge, hpositive⟩ := h
    have hz (i : V) (hi : i.val < 21) : gaps s i = 0 := by
      by_contra hn
      have hg := active a i hpositive (lt_of_le_of_ne (hgap i) (Ne.symm hn))
      have hi23 : i ≠ 23 := by intro he; subst i; omega
      simp only [zeroAllowed, ha, hi23, false_or] at hg
      omega
    apply transfer _ _ _ 22 23 (by decide) _ (low_profile s hz)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hgap 21))
      (neg_nonpos.mpr (add_nonneg (hgap 21) (hgap 22)))
  · have hz (i : V) (hi : 1 < i.val) (hne : i ≠ 23) : gaps s i = 0 := by
      by_contra hn
      have hg := lt_of_le_of_ne (hgap i) (Ne.symm hn)
      have hall := active i i hg hg
      simp only [zeroAllowed, hne, false_or, and_self] at hall
      exact h ⟨i, hne, by omega, hg⟩
    apply transfer _ _ _ 0 1 (by decide) _ (high_profile s hz)
    exact mul_nonneg (add_nonneg (hgap 0) (hgap 1)) (hgap 1)

end

end WordOrderFour
