import Collatz.Community.Ledger.TailResidenceExceptional

/-! # An unbounded ordinary orbit has no repeated shortcut value

Every ordinary iterate is a shortcut iterate or `3 m + 1` for an odd shortcut
iterate `m`. So a repeated shortcut value would bound the shortcut orbit and
with it the ordinary orbit. This removes the injectivity hypothesis from the
residence bound `card_tail_times_le_bad`.
-/

namespace CollatzConjecture
namespace AllClockAncestors

open Function InselmannHeightBand

private theorem step_even_eq {x : ℕ} (h : Even x) : collatzStep x = shortcutStep x := by
  unfold shortcutStep collatzStep
  rw [ite_eq_left h, ite_eq_left h]

private theorem step_odd_eq {x : ℕ} (h : ¬Even x) : collatzStep x = 3 * x + 1 := by
  unfold collatzStep
  rw [ite_eq_right h]

private theorem step_after_odd {x : ℕ} (h : ¬Even x) :
    collatzStep (3 * x + 1) = shortcutStep x := by
  have h2 : Even (3 * x + 1) := by
    rw [Nat.even_iff] at h ⊢
    omega
  unfold shortcutStep collatzStep
  rw [ite_eq_left h2, ite_eq_right h]

/-- Every ordinary iterate is a shortcut iterate or `3 m + 1` for an odd shortcut iterate `m`. -/
theorem ordinary_iterate_cases (r : ℕ) : ∀ k, ∃ s,
    collatzStep^[k] r = shortcutStep^[s] r ∨
      (collatzStep^[k] r = 3 * shortcutStep^[s] r + 1 ∧ ¬Even (shortcutStep^[s] r)) := by
  intro k
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨s, h | ⟨h, hodd⟩⟩ := ih
    · by_cases he : Even (shortcutStep^[s] r)
      · refine ⟨s + 1, Or.inl ?_⟩
        rw [iterate_succ_apply', h, step_even_eq he, iterate_succ_apply' shortcutStep s r]
      · refine ⟨s, Or.inr ⟨?_, he⟩⟩
        rw [iterate_succ_apply', h, step_odd_eq he]
    · refine ⟨s + 1, Or.inl ?_⟩
      rw [iterate_succ_apply', h, step_after_odd hodd, iterate_succ_apply' shortcutStep s r]

/-- **No repeated shortcut value on an unbounded orbit.** -/
theorem shortcut_orbit_injective_of_unbounded {r : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) :
    ∀ i j : ℕ, shortcutStep^[i] r = shortcutStep^[j] r → i = j := by
  intro i j hij
  by_contra hne
  have hbdd : ∃ B, ∀ m, shortcutStep^[m] r ≤ B := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact orbit_bounded_of_repeat h hij
    · exact orbit_bounded_of_repeat h hij.symm
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨k, hk⟩ := hescape (3 * B + 1)
  obtain ⟨s, h | ⟨h, _⟩⟩ := ordinary_iterate_cases r k
  · have := hB s
    omega
  · have := hB s
    omega

/-- The residence bound for an unbounded ordinary orbit. -/
theorem card_tail_times_le_bad_of_unbounded {r X : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (Tm : Finset ℕ)
    (hle : ∀ t ∈ Tm, shortcutStep^[t] r ≤ X)
    (htail : ∀ t ∈ Tm, ∀ s,
      2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[s] (shortcutStep^[t] r) : ℝ)) :
    Tm.card ≤ (badSources X).card :=
  card_tail_times_le_bad (shortcut_orbit_injective_of_unbounded hescape) Tm hle htail

/-- The same with the exceptional-set bound as an explicit hypothesis. -/
theorem card_tail_times_le_power_of_unbounded {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {r X : ℕ} (hX : 1 ≤ X)
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (Tm : Finset ℕ)
    (hle : ∀ t ∈ Tm, shortcutStep^[t] r ≤ X)
    (htail : ∀ t ∈ Tm, ∀ s,
      2 * (X : ℝ) ^ (1 / 16 : ℝ) < (shortcutStep^[s] (shortcutStep^[t] r) : ℝ)) :
    (Tm.card : ℝ) ≤ C * (X : ℝ) ^ (1 - D) :=
  card_tail_times_le_power hbad hX (shortcut_orbit_injective_of_unbounded hescape) Tm hle htail

end AllClockAncestors
end CollatzConjecture
