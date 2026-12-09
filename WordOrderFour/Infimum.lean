import WordOrderFour
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.GroupWithZero

namespace WordOrderFour

open scoped BigOperators Topology
open Filter

noncomputable section

set_option maxRecDepth 8192

/-- Additional positions used to approach the extremal two-point assignment. -/
private def extra (m : Fin 25) (i : V) : Prop := i ≠ 0 ∧ i ≠ 23 ∧ i.val + 1 < m.val

private instance (m : Fin 25) (i : V) : Decidable (extra m i) := by
  unfold extra
  infer_instance

private def extraPositions (m : Fin 25) : Finset V := Finset.univ.filter (extra m)

private theorem support_checked : ∀ m : Fin 25, 2 ≤ m.val →
    (extraPositions m).card + 2 = m.val := by
  native_decide

private def endpointWeight (m : Fin 25) (t : ℝ) : ℝ :=
  (1 - ((extraPositions m).card : ℝ)*t)/2

private def approach (m : Fin 25) (t : ℝ) (i : V) : ℝ :=
  if i = 0 ∨ i = 23 then endpointWeight m t else if extra m i then t else 0

private theorem qzero (m : Fin 25) : approach m 0 = perturb 0 (1/2) (1/2) 0 23 := by
  funext i
  by_cases ha : i = 0
  · subst i
    norm_num [approach, endpointWeight, perturb, spike]
  · by_cases hb : i = 23
    · subst i
      norm_num [approach, endpointWeight, perturb, spike]
    · simp [approach, perturb, spike, ha, hb]

private theorem qmass (m : Fin 25) (t : ℝ) : (∑ i, approach m t i) = 1 := by
  have each (i : V) : approach m t i =
      (if i = 0 then endpointWeight m t else 0) +
      (if i = 23 then endpointWeight m t else 0) +
      (if extra m i then t else 0) := by
    by_cases ha : i = 0
    · subst i
      simp [approach, extra]
    · by_cases hb : i = 23
      · subst i
        simp [approach, extra, ha]
      · simp [approach, ha, hb]
  simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_filter]
  change endpointWeight m t + endpointWeight m t + ∑ _i ∈ extraPositions m, t = 1
  simp [Finset.sum_const, endpointWeight, nsmul_eq_mul] <;> ring

private theorem qnonneg (m : Fin 25) (t : ℝ) (ht : 0 < t) (he : 0 < endpointWeight m t) :
    ∀ i, 0 ≤ approach m t i := by
  intro i
  unfold approach
  split
  · exact he.le
  · split
    · exact ht.le
    · exact le_refl _

private theorem qcount (m : Fin 25) (t : ℝ) (hm : 2 ≤ m.val)
    (ht : 0 < t) (he : 0 < endpointWeight m t) :
    support (approach m t) = m.val := by
  have h : Finset.univ.filter (fun i : V => 0 < approach m t i) =
      insert (0 : V) (insert 23 (extraPositions m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    by_cases ha : i = 0
    · subst i
      simp [approach, he, Set.mem_setOf_eq]
    · by_cases hb : i = 23
      · subst i
        simp [approach, he, Set.mem_setOf_eq]
      · by_cases he₀ : extra m i <;> simp [approach, ha, hb, ht, extraPositions, he₀, Set.mem_setOf_eq]
  unfold support
  rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · exact support_checked m hm
  · simp [extraPositions, extra]
  · simp [extraPositions, extra]

private theorem continuous_approach (m : Fin 25) (i : V) :
    Continuous (fun t => approach m t i) := by
  by_cases h : i = 0 ∨ i = 23
  · simp only [approach, if_pos h, endpointWeight]
    fun_prop
  · by_cases he : extra m i
    · simp only [approach, if_neg h, if_pos he]
      exact continuous_id
    · simpa [approach, h, he] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

private theorem contConstant (m : Fin 25) :
    Continuous (endpointWeight m) := by
  unfold endpointWeight
  fun_prop

private theorem contD {f : ℝ → V → ℝ} (hf : ∀ i, Continuous (fun t => f t i)) :
    Continuous (fun t => D (f t)) := by
  unfold D
  fun_prop

private theorem contR {f : ℝ → V → ℝ} (hf : ∀ i, Continuous (fun t => f t i)) :
    Continuous (fun t => R (f t)) := by
  unfold R
  fun_prop

private theorem contL {f : ℝ → V → ℝ} (hf : ∀ i, Continuous (fun t => f t i)) :
    Continuous (fun t => L (f t)) := by
  simp only [L, Finset.min'_eq_inf', Finset.inf'_image]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun σ _ => contD (fun i => hf (σ i)))

/-- Scores of normalized distributions of a prescribed support size. -/
def scores (m : ℕ) : Set ℝ :=
  {z | ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ support p = m ∧
    L p < R p ∧ omega p = z}

attribute [local irreducible] D L R

/-- Every support size of at least two has the same infimum, including the unattained cases. -/
theorem support_infimum (m : ℕ) (hm₁ : 2 ≤ m) (hm₂ : m ≤ 24) :
    IsGLB (scores m) (-(66/49 : ℝ)) := by
  classical
  let k : Fin 25 := ⟨m, by omega⟩
  let q := approach k
  have hq0 : q 0 = perturb 0 (1/2) (1/2) 0 23 := qzero k
  have h0 : L (q 0) < R (q 0) ∧ omega (q 0) = -(66/49 : ℝ) := by
    rw [hq0]
    exact (perturb_score_iff 0 (1/2) (1/2) 0 23 (by decide) (by norm_num)).mpr
      ⟨by norm_num, by decide⟩
  have hd := contD (continuous_approach k)
  have hr := contR (continuous_approach k)
  have hl := contL (continuous_approach k)
  have hl0 : ContinuousAt (fun t => L (q t)) 0 := hl.continuousAt
  have hr0 : ContinuousAt (fun t => R (q t)) 0 := hr.continuousAt
  have hd0 : ContinuousAt (fun t => D (q t)) 0 := hd.continuousAt
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, L (q t) < R (q t) :=
    (hl0.eventually_lt hr0 h0.1).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hending : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < endpointWeight k t := by
    have hh : 0 < endpointWeight k 0 := by norm_num [endpointWeight]
    exact (continuousAt_const.eventually_lt (contConstant k).continuousAt hh).filter_mono
      nhdsWithin_le_nhds
  have hmembers : ∀ᶠ t : ℝ in 𝓝[>] 0, omega (q t) ∈ scores m := by
    filter_upwards [hevent, hpos, hending] with t ht htp hte
    exact ⟨q t, qnonneg k t htp hte, qmass k t, qcount k t hm₁ htp hte, ht, rfl⟩
  have hcont : ContinuousAt (fun t => omega (q t)) 0 :=
    (hr0.sub hd0).div (hr0.sub hl0)
      (ne_of_gt (sub_pos.mpr h0.1))
  have hlim : Tendsto (fun t => omega (q t)) (𝓝[>] 0) (𝓝 (-(66/49 : ℝ))) := by
    rw [← h0.2]
    exact hcont.continuousWithinAt
  refine ⟨?_, ?_⟩
  · rintro z ⟨p, hp, _, _, hden, rfl⟩
    exact omega_lower_bound p hp hden
  · intro z hz
    exact ge_of_tendsto hlim (hmembers.mono fun _ hs => hz hs)

/-- For normalized probabilities, the infimum is attained at exactly these support sizes. -/
theorem support_attainment (m : ℕ) :
    -(66/49 : ℝ) ∈ scores m ↔ m ∈ ({2, 22, 23, 24} : Finset ℕ) := by
  constructor
  · rintro ⟨p, hp, _, hm, hd, he⟩
    exact (equality_support_iff m).mp ⟨p, hp, hm, hd, he⟩
  · intro hm
    have hne : (0 : V) ≠ 23 := by decide
    have hrev : (23 : V) = reversed 0 := by decide
    have make (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ c+x) (hy : 0 ≤ c+y)
        (hxy : 0 < x*y) (hmass : 24*c+x+y = 1) (hs : support (perturb c x y 0 23) = m) :
        -(66/49 : ℝ) ∈ scores m := by
      have hw := (perturb_score_iff c x y 0 23 hne hxy.le).mpr ⟨hxy, hrev⟩
      refine ⟨perturb c x y 0 23, ?_, (perturb_mass c x y 0 23 hne).trans hmass,
        hs, hw.1, hw.2⟩
      intro i
      by_cases ha : i = 0
      · subst i
        simpa [perturb, spike, hne] using hx
      · by_cases hb : i = 23
        · subst i
          simpa [perturb, spike, hne.symm] using hy
        · simpa [perturb, spike, ha, hb] using hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · apply make 0 (1/2) (1/2) <;> norm_num [support_perturb, hne]
    · apply make (1/22) (-1/22) (-1/22) <;> norm_num [support_perturb, hne]
    · apply make (2/45) (-2/45) (-1/45) <;> norm_num [support_perturb, hne]
    · apply make (3/69) (-2/69) (-1/69) <;> norm_num [support_perturb, hne]

end
end WordOrderFour
