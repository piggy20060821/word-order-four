import WordOrderFour.Base

namespace WordOrderFour

open scoped BigOperators

set_option maxRecDepth 8192

noncomputable section

def spike (a : V) (x : ℝ) (i : V) : ℝ := if i = a then x else 0

/-- A constant background with exceptions at the two marked vertices. -/
def perturb (c x y : ℝ) (a b : V) (i : V) : ℝ := c + spike a x i + spike b y i

def reversed (a : V) : V := ⟨23 - a.val, by omega⟩

theorem distance_six_iff (a b : V) : distN a b = 6 ↔ b = reversed a :=
  (by native_decide : ∀ a b : V, distN a b = 6 ↔ b = reversed a) a b

private def cross (p q : V → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * (distN i j : ℝ)

private lemma cross_add_left (p q r : V → ℝ) :
    cross (fun i => p i + q i) r = cross p r + cross q r := by
  simp only [cross, add_mul, Finset.sum_add_distrib]

private lemma cross_add_right (p q r : V → ℝ) :
    cross p (fun i => q i + r i) = cross p q + cross p r := by
  simp only [cross, mul_add, add_mul, Finset.sum_add_distrib]

private lemma cross_symm (p q : V → ℝ) : cross p q = cross q p := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_symm i j, mul_comm (p i) (q j)]

private lemma row_real (a : V) : (∑ b, (distN a b : ℝ)) = 72 := by
  exact_mod_cast dist_rows a

private lemma cross_const (c z : ℝ) :
    cross (fun _ => c) (fun _ => z) = 1728 * c * z := by
  simp only [cross, ← Finset.mul_sum, row_real, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma cross_spike_const (a : V) (x c : ℝ) :
    cross (spike a x) (fun _ => c) = 72 * c * x := by
  simp only [cross, ← Finset.mul_sum, row_real]
  simp [spike, ite_mul]
  ring

private lemma cross_spike (a b : V) (x y : ℝ) :
    cross (spike a x) (spike b y) = x * y * (distN a b : ℝ) := by
  simp [cross, spike, mul_ite, ite_mul]

def constantEnergy (c x y : ℝ) : ℝ := 1728*c^2 + 144*c*(x+y)

theorem perturb_observed (c x y : ℝ) (a b : V) :
    D (perturb c x y a b) = constantEnergy c x y + 2*x*y*(distN a b : ℝ) := by
  change cross (fun i => c + spike a x i + spike b y i)
    (fun i => c + spike a x i + spike b y i) = _
  simp only [cross_add_left, cross_add_right, cross_const,
    cross_spike_const, cross_spike, dist_diag, Nat.cast_zero, mul_zero]
  rw [cross_symm (fun _ => c) (spike a x), cross_symm (fun _ => c) (spike b y),
    cross_spike_const, cross_spike_const, dist_symm b a]
  unfold constantEnergy
  ring

private lemma perturb_sums (c x y : ℝ) (a b : V) (hab : a ≠ b) :
    (∑ i, perturb c x y a b i) = 24*c+x+y ∧
    (∑ i, (perturb c x y a b i)^2) = 24*c^2+(2*c*x+x^2)+(2*c*y+y^2) := by
  have sqAt (i : V) : (perturb c x y a b i)^2 =
      c^2 + spike a (2*c*x+x^2) i + spike b (2*c*y+y^2) i := by
    by_cases ha : i = a
    · subst i
      simp [perturb, spike, hab]
      ring
    · by_cases hb : i = b <;> simp [perturb, spike, ha, hb, hab.symm] <;> ring
  constructor
  · simp [perturb, spike, Finset.sum_add_distrib, nsmul_eq_mul]
  · simp only [sqAt]
    simp [spike, Finset.sum_add_distrib, nsmul_eq_mul]

theorem perturb_mass (c x y : ℝ) (a b : V) (hab : a ≠ b) :
    (∑ i, perturb c x y a b i) = 24*c+x+y :=
  (perturb_sums c x y a b hab).1

theorem perturb_random (c x y : ℝ) (a b : V) (hab : a ≠ b) :
    R (perturb c x y a b) = constantEnergy c x y + 2*x*y*(72/23 : ℝ) := by
  rw [R, (perturb_sums c x y a b hab).1, (perturb_sums c x y a b hab).2]
  unfold constantEnergy
  ring

theorem perturb_comp (c x y : ℝ) (a b : V) (σ : Equiv.Perm V) :
    perturb c x y a b ∘ σ = perturb c x y (σ.symm a) (σ.symm b) := by
  funext i
  have h (j : V) : σ i = j ↔ i = σ.symm j := by
    simpa only [σ.apply_symm_apply] using
      (σ.injective.eq_iff : σ i = σ (σ.symm j) ↔ i = σ.symm j)
  simp only [Function.comp_apply, perturb, spike, h]

private lemma adjPlacement (a b : V) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm V, σ 0 = a ∧ σ 1 = b := by
  let s := Equiv.swap (0 : V) a
  have hs : s 0 = a := Equiv.swap_apply_left ..
  have hi : a ≠ s 1 := by
    intro he
    exact (by decide : (0 : V) ≠ 1) (s.injective (hs.trans he))
  let σ := s.trans (Equiv.swap (s 1) b)
  refine ⟨σ, ?_, ?_⟩
  · change Equiv.swap (s 1) b (s 0) = a
    rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hi hab
  · exact Equiv.swap_apply_left ..

theorem perturb_min (c x y : ℝ) (a b : V) (hab : a ≠ b) (hxy : 0 ≤ x*y) :
    L (perturb c x y a b) = constantEnergy c x y + 2*x*y := by
  have hmul : 0 ≤ 2*x*y := by linarith only [hxy]
  apply le_antisymm
  · obtain ⟨σ, h₀, h₁⟩ := adjPlacement a b hab
    have ha : σ.symm a = 0 := (σ.symm_apply_eq.mpr h₀.symm)
    have hb : σ.symm b = 1 := (σ.symm_apply_eq.mpr h₁.symm)
    simpa only [perturb_comp, ha, hb, perturb_observed, dist_adjacent, Nat.cast_one,
      mul_one] using L_le (perturb c x y a b) σ
  · apply le_L
    intro σ
    rw [perturb_comp, perturb_observed]
    have hd : (1 : ℝ) ≤ distN (σ.symm a) (σ.symm b) := by
      exact_mod_cast (dist_bounds (σ.symm.injective.ne hab)).1
    exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hd hmul) _

attribute [local irreducible] D L R

theorem perturb_score_iff (c x y : ℝ) (a b : V) (hab : a ≠ b) (hxy : 0 ≤ x*y) :
    (L (perturb c x y a b) < R (perturb c x y a b) ∧
      omega (perturb c x y a b) = -(66/49 : ℝ)) ↔
    (0 < x*y ∧ b = reversed a) := by
  have den : R (perturb c x y a b) - L (perturb c x y a b) =
      2*x*y*((72/23 : ℝ)-1) := by
    rw [perturb_random c x y a b hab, perturb_min c x y a b hab hxy]
    ring
  have num : R (perturb c x y a b) - D (perturb c x y a b) =
      2*x*y*((72/23 : ℝ)-distN a b) := by
    rw [perturb_random c x y a b hab, perturb_observed]
    ring
  have hden : L (perturb c x y a b) < R (perturb c x y a b) ↔ 0 < x*y := by
    rw [← sub_pos, den]
    constructor <;> intro h <;> linarith only [h]
  rw [hden]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, (distance_six_iff a b).mp ?_⟩
    have hk : 2*x*y ≠ 0 := by intro h; linarith only [h, hp]
    have hpos : 0 < R (perturb c x y a b) - L (perturb c x y a b) := sub_pos.mpr (hden.mpr hp)
    rw [omega, div_eq_iff (ne_of_gt hpos), num, den] at hs
    have hd : (distN a b : ℝ) = 6 := by
      have ht : 2*x*y*((72/23 : ℝ)-distN a b) = 2*x*y*((72/23 : ℝ)-6) := by
        rw [hs]
        ring
      have hc := mul_left_cancel₀ hk ht
      linarith
    exact_mod_cast hd
  · rintro ⟨hp, hrev⟩
    refine ⟨hp, ?_⟩
    have hpos := sub_pos.mpr (hden.mpr hp)
    have hd := (distance_six_iff a b).mpr hrev
    rw [omega, div_eq_iff (ne_of_gt hpos), num, den, hd]
    push_cast
    ring

end

end WordOrderFour
