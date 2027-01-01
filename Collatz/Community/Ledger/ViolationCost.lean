import Mathlib
import Collatz.Community.Ledger.BlockDriftLower

/-!
# A violating restart pays the full window (n-a9bd8a5d1a §3)

`T = shortcutStep`. Every start in `[1,15]` reaches `1` (finite check). So if a positive `r`
never reaches `1`, its orbit stays `≥ 16` forever. Then for every `m` the row bound of
`BlockDriftLower.block_bounds` holds over `m` complete blocks: `∑_{j<m} (W_j^2 - 128) ≥ 28 m - 24 ρ`.
With `m = ⌊(M - τ)/64⌋ ≥ ⌊M/128⌋` (for `τ ≤ M/2`) this is the brief's cost of a violation.
-/

namespace CollatzConjecture.ViolationCost

open Function CollatzConjecture.BlockDriftLower

/-- Every `1 ≤ x ≤ 15` reaches `1` within `20` shortcut steps. -/
theorem small_reach : ∀ x < 16, 0 < x → ∃ s < 20, shortcutStep^[s] x = 1 := by decide

/-- A positive start that never reaches `1` stays at least `16` at every date. -/
theorem ge_sixteen {r : ℕ} (hr : 0 < r) (hno : ∀ s, shortcutStep^[s] r ≠ 1) :
    ∀ t, 16 ≤ shortcutStep^[t] r := by
  intro t
  by_contra h
  push_neg at h
  have hpos : 0 < shortcutStep^[t] r := by
    rcases Nat.eq_zero_or_pos (shortcutStep^[t] r) with h0 | h0
    · exfalso
      -- 0 is fixed, so the orbit would be 0 from then on; but r > 0 never maps to 0
      have keep : ∀ u y, 0 < y → 0 < shortcutStep^[u] y := by
        intro u
        induction u with
        | zero => intro y hy; simpa using hy
        | succ u ih =>
          intro y hy
          rw [iterate_succ_apply]
          refine ih _ ?_
          rcases Nat.mod_two_eq_zero_or_one y with he | ho
          · rw [TenHalvingMerger.step_of_even he]
            have : y ≠ 1 := by omega
            omega
          · rw [TenHalvingMerger.step_of_odd ho]; omega
      exact absurd h0 (Nat.pos_iff_ne_zero.mp (keep t r hr))
    · exact h0
  obtain ⟨s, -, hs⟩ := small_reach _ h hpos
  exact hno (s + t) (by rw [iterate_add_apply]; exact hs)

/-- **Cost of a violation.** If `0 < r ≤ 2^ρ` never reaches `1`, then for every `m`,
`28 m - 24 ρ ≤ ∑_{j<m} (W_j^2 - 128) ≤ 3968 m`. -/
theorem violation_cost {r ρ : ℕ} (hr0 : 0 < r) (hr : r ≤ 2 ^ ρ)
    (hno : ∀ s, shortcutStep^[s] r ≠ 1) (m : ℕ) :
    28 * (m : ℤ) - 24 * (ρ : ℤ) ≤ ∑ j ∈ Finset.range m, (blockW r j ^ 2 - 128) ∧
      ∑ j ∈ Finset.range m, (blockW r j ^ 2 - 128) ≤ 3968 * (m : ℤ) := by
  have g := ge_sixteen hr0 hno
  exact block_bounds hr (fun i _ => g i) (le_trans (by norm_num) (g _))

/-- With `τ ≤ M/2` and `m = (M - τ)/64`, the window has at least `M/128` complete blocks. -/
theorem blocks_ge {M τ : ℕ} (hτ : τ ≤ M / 2) : M / 128 ≤ (M - τ) / 64 := by
  have : M / 128 = (M / 2) / 64 := by rw [Nat.div_div_eq_div_mul]
  rw [this]
  exact Nat.div_le_div_right (by omega)

end CollatzConjecture.ViolationCost
