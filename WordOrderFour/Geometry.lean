import WordOrderFour.Perturbation

namespace WordOrderFour

/-- Position, starting at zero, of constituent c in a rank vector. -/
def rankPosition (v : V) (c : Fin 4) : Fin 4 :=
  ⟨(((orders[v.val]!)[c.val]!) - 1) % 4, Nat.mod_lt _ (by decide)⟩

theorem rank_vectors_complete :
    (∀ v : V, ∀ a b : Fin 4, rankPosition v a = rankPosition v b → a = b) ∧
    (∀ π : Equiv.Perm (Fin 4), ∃ v : V, ∀ a, rankPosition v a = π a) ∧
    (∀ v w : V, (∀ a, rankPosition v a = rankPosition w a) → v = w) := by
  native_decide

theorem reversal_positions :
    ∀ v : V, ∀ a : Fin 4, (rankPosition (reversed v) a).val = 3 - (rankPosition v a).val := by
  native_decide

/-- Swapping adjacent ranks implements an adjacent swap of the corresponding constituents. -/
def adjacent (v w : V) : Prop := ∃ i : Fin 3, ∀ a : Fin 4,
  rankPosition w a = Equiv.swap (⟨i.val, by omega⟩ : Fin 4)
    ⟨i.val + 1, by omega⟩ (rankPosition v a)

instance (v w : V) : Decidable (adjacent v w) := by
  unfold adjacent
  infer_instance

theorem adjacent_iff_distance_one : ∀ v w : V, adjacent v w ↔ distN v w = 1 := by
  native_decide

private theorem triangle : ∀ v u w : V, distN v w ≤ distN v u + distN u w := by
  native_decide

private theorem next_vertex :
    ∀ v w : V, v ≠ w → ∃ u : V, adjacent v u ∧ distN u w + 1 = distN v w := by
  native_decide

inductive SwapPath : V → V → ℕ → Prop where
  | stay (v : V) : SwapPath v v 0
  | step {v u w : V} {n : ℕ} : adjacent v u → SwapPath u w n → SwapPath v w (n+1)

private theorem path_lower {v w : V} {n : ℕ} (h : SwapPath v w n) : distN v w ≤ n := by
  induction h with
  | stay v => simp
  | @step v u w n hadj _ ih =>
    have hb := triangle v u w
    rw [(adjacent_iff_distance_one v u).mp hadj] at hb
    omega

private theorem shortest_path (v w : V) (n : ℕ) (h : distN v w = n) : SwapPath v w n := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hvw : v = w
    · subst v
      simp only [dist_diag] at h
      subst n
      exact SwapPath.stay _
    · obtain ⟨u, hadj, hn⟩ := next_vertex v w hvw
      have hp := ih (distN u w) (by omega) u rfl
      simpa only [hn, h] using SwapPath.step hadj hp

theorem distance_is_shortest (v w : V) :
    IsLeast {n : ℕ | SwapPath v w n} (distN v w) :=
  ⟨shortest_path v w _ rfl, fun _ h => path_lower h⟩

end WordOrderFour
