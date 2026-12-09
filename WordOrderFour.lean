import WordOrderFour.Bound
import WordOrderFour.Mean
import WordOrderFour.Geometry
import WordOrderFour.Support

namespace WordOrderFour

attribute [local irreducible] D L R

/-- The four-constituent swap-distance index is bounded below by -66/49. -/
theorem omega_lower_bound (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hden : L p < R p) :
    -(66/49 : ℝ) ≤ omega p := by
  unfold omega
  apply (le_div_iff₀ (sub_pos.mpr hden)).2
  linarith only [core_bound p hp]

/-- Equality occurs precisely for two exceptions of the same strict sign at reversed orders. -/
theorem omega_eq_iff (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (L p < R p ∧ omega p = -(66/49 : ℝ)) ↔
    ∃ c x y : ℝ, ∃ a : V, 0 < x*y ∧ p = perturb c x y a (reversed a) := by
  constructor
  · rintro ⟨hden, he⟩
    have heq : 49 * D p + 66 * L p = 115 * R p := by
      rw [omega, div_eq_iff (ne_of_gt (sub_pos.mpr hden))] at he
      linarith only [he]
    obtain ⟨c, x, y, a, b, hne, hxy, rfl⟩ := tight_profile p hp heq
    obtain ⟨hpos, hrev⟩ := (perturb_score_iff c x y a b hne hxy).mp ⟨hden, he⟩
    exact ⟨c, x, y, a, hpos, congrArg (perturb c x y a) hrev⟩
  · rintro ⟨c, x, y, a, hxy, rfl⟩
    have hd : distN a (reversed a) = 6 := (distance_six_iff a _).mpr rfl
    have hne : a ≠ reversed a := by
      intro he
      rw [← he, dist_diag] at hd
      contradiction
    exact (perturb_score_iff c x y a _ hne hxy.le).mpr ⟨hxy, rfl⟩

/-- The support sizes on which the sharp value is attained. -/
theorem equality_support_iff (m : ℕ) :
    (∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ support p = m ∧
      L p < R p ∧ omega p = -(66/49 : ℝ)) ↔ m ∈ ({2, 22, 23, 24} : Finset ℕ) := by
  constructor
  · rintro ⟨p, hp, hm, hd, he⟩
    obtain ⟨c, x, y, a, hxy, rfl⟩ := (omega_eq_iff p hp).mp ⟨hd, he⟩
    rw [← hm]
    have hne : a ≠ reversed a := by
      have hh : distN a (reversed a) = 6 := (distance_six_iff a _).mpr rfl
      intro h
      rw [← h, dist_diag] at hh
      contradiction
    exact perturb_support_cases c x y a _ hne hp hxy
  · exact attained_support_examples m

end WordOrderFour
