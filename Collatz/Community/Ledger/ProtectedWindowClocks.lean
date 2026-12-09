import Collatz.Ledger.ProtectedShortcutClocks

namespace CollatzConjecture.ProtectedWindowClocks

/-- At least one merger clock must outgrow the protected window. -/
theorem max_clock_gt {L n f i z : ℕ} (h : ShortcutClockProtected L L n)
    (hz : z < n) (he : shortcutStep^[i] z = shortcutStep^[f] n) :
    L < max f i := by
  by_cases hf : f ≤ L
  · have ho := h f hf i z hz he
    have hi := shortcutOddCount_le i z
    omega
  · omega

/-- The clock bound is measured against the actual starting height. -/
theorem start_lt_six_pow_max_clock {L n f i z : ℕ}
    (h : ShortcutClockProtected L L n) (hn : n < 6 ^ L)
    (hz : z < n) (he : shortcutStep^[i] z = shortcutStep^[f] n) :
    n < 6 ^ (max f i) := by
  exact hn.trans_le (Nat.pow_le_pow_right (by decide : 0 < 6)
    (max_clock_gt h hz he).le)

/-- The size-controlled CRT witnesses exclude all mergers whose joint clock is too small. -/
theorem exists_start_dependent_clock_obstruction (L : ℕ) (hL : 12 ≤ L) :
    ∃ n, 3 ^ L ≤ n ∧ n < 6 ^ L ∧ MixedShortcutCandidate n ∧
      ∀ f i z, z < n → shortcutStep^[i] z = shortcutStep^[f] n →
        L < max f i ∧ n < 6 ^ (max f i) := by
  obtain ⟨n, hlo, hhi, hc, hp⟩ := exists_small_protected_mixedShortcut L hL
  exact ⟨n, hlo, hhi, hc, fun f i z hz he =>
    ⟨max_clock_gt hp hz he, start_lt_six_pow_max_clock hp hhi hz he⟩⟩

/-- A possibly start-dependent schedule bounded by the protected scale misses some
candidate in the exact size band. -/
theorem exists_schedule_failure (L : ℕ) (hL : 12 ≤ L) (F I : ℕ → ℕ)
    (hF : ∀ n, 3 ^ L ≤ n → n < 6 ^ L → F n ≤ L)
    (hI : ∀ n, 3 ^ L ≤ n → n < 6 ^ L → I n ≤ L) :
    ∃ n, 3 ^ L ≤ n ∧ n < 6 ^ L ∧ MixedShortcutCandidate n ∧
      ∀ f ≤ F n, ∀ i ≤ I n, ∀ z < n,
        shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  obtain ⟨n, hlo, hhi, hc, hp⟩ := exists_start_dependent_clock_obstruction L hL
  refine ⟨n, hlo, hhi, hc, ?_⟩
  intro f hf i hi z hz he
  have := (hp f i z hz he).1
  have := hF n hlo hhi
  have := hI n hlo hhi
  omega

/-- Even a schedule depending arbitrarily on the actual start fails if its two
clocks satisfy the indicated logarithmic-size budget on the candidate band. -/
theorem exists_height_schedule_failure (L : ℕ) (hL : 12 ≤ L) (F I : ℕ → ℕ)
    (hbudget : ∀ n, 3 ^ L ≤ n → n < 6 ^ L → MixedShortcutCandidate n →
      6 ^ (max (F n) (I n)) ≤ n) :
    ∃ n, 3 ^ L ≤ n ∧ n < 6 ^ L ∧ MixedShortcutCandidate n ∧
      ∀ f ≤ F n, ∀ i ≤ I n, ∀ z < n,
        shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  obtain ⟨n, hlo, hhi, hc, hp⟩ := exists_start_dependent_clock_obstruction L hL
  refine ⟨n, hlo, hhi, hc, ?_⟩
  intro f hf i hi z hz he
  have hclock : max f i ≤ max (F n) (I n) :=
    max_le (hf.trans (le_max_left _ _)) (hi.trans (le_max_right _ _))
  have hpower : 6 ^ (max f i) ≤ 6 ^ (max (F n) (I n)) :=
    Nat.pow_le_pow_right (by decide : 0 < 6) hclock
  exact (Nat.not_lt_of_ge (hbudget n hlo hhi hc)) ((hp f i z hz he).2.trans_le hpower)

/-- A global actual-start logarithmic budget cannot cover the remaining candidates. -/
theorem exists_global_height_schedule_failure (F I : ℕ → ℕ)
    (hbudget : ∀ n, MixedShortcutCandidate n → 6 ^ (max (F n) (I n)) ≤ n) :
    ∃ n, 3 ^ 12 ≤ n ∧ n < 6 ^ 12 ∧ MixedShortcutCandidate n ∧
      ∀ f ≤ F n, ∀ i ≤ I n, ∀ z < n,
        shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  exact exists_height_schedule_failure 12 (by omega) F I
    (fun n _ _ hc => hbudget n hc)

end CollatzConjecture.ProtectedWindowClocks
