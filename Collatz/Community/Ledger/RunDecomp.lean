import Mathlib
import Collatz.Community.Ledger.OddRunExact

/-!
# Every maximal odd run has the form `2^k h - 1`, `h` odd

`T = shortcutStep`. If `T^i y` is odd for every `i < k`, then `2^k ∣ y + 1`
(`pow_dvd_succ`). If moreover `T^k y` is even, then `y = 2^k h - 1` with `h` odd (`run_decomp`).
This is the input that lets `OddRunExact`, `RunStepOrbit` and `RunChainBound` be applied to the
maximal odd runs of any orbit (n-8b5095fe8f, (U′)).
-/

namespace CollatzConjecture.RunDecomp

open Function

theorem pow_dvd_succ : ∀ (k y : ℕ), (∀ i < k, shortcutStep^[i] y % 2 = 1) → 2 ^ k ∣ y + 1
  | 0, y, _ => by simp
  | k + 1, y, h => by
    have h0 : y % 2 = 1 := h 0 (by omega)
    have ih := pow_dvd_succ k (shortcutStep y) (fun i hi => by
      have := h (i + 1) (by omega); rwa [iterate_succ_apply] at this)
    rw [TenHalvingMerger.step_of_odd h0] at ih
    have e : 2 * ((3 * y + 1) / 2 + 1) = 3 * (y + 1) := by omega
    have d3 : 2 ^ (k + 1) ∣ 3 * (y + 1) := by
      rw [← e, pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 ih
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)) d3)

/-- **Run decomposition.** `k` odd steps followed by an even value: `y = 2^k h - 1`, `h` odd. -/
theorem run_decomp (k y : ℕ) (hodd : ∀ i < k, shortcutStep^[i] y % 2 = 1)
    (heven : shortcutStep^[k] y % 2 = 0) :
    ∃ h, h % 2 = 1 ∧ y = 2 ^ k * h - 1 := by
  obtain ⟨h, hh⟩ := pow_dvd_succ k y hodd
  have hpos : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hh; omega
    · exact h0
  have hy : y = 2 ^ k * h - 1 := by omega
  refine ⟨h, ?_, hy⟩
  rw [hy, OddRunExact.run_iter k h hpos] at heven
  rcases Nat.mod_two_eq_zero_or_one h with he | ho
  · exfalso
    have : (3 ^ k * h) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
    have hp : 0 < 3 ^ k * h := Nat.mul_pos (by positivity) hpos
    omega
  · exact ho

end CollatzConjecture.RunDecomp
