import Mathlib
import Collatz.Community.Ledger.PreimageCounts

/-! # A Fibonacci bound for the levels of the inverse tree

`T = shortcutStep`, `preimages k a = {n | T^k n = a}` (`PreimageCounts`). A target `a` with
`a % 3 = 2` has the two parents `2a` and `(2a - 1) / 3`, and then `2a ≡ 1 (mod 3)` has the single
parent `4a`. So a branching is followed by a level without branching on the doubling side, and
the level sizes obey the Fibonacci inequality:

* `card_preimages_le_fib`: `#preimages k a ≤ fib (k + 2)`, against the trivial `2^k`;
* `card_reach_within_le`: at most `fib (k + 4)` starts reach `a` within `k` steps. With `a = 1`:
  at most `fib (k + 4)` numbers have total stopping time at most `k`. -/

namespace CollatzConjecture.PreimageFibonacciBound

open CollatzConjecture Finset PreimageCounts

/-- The level sizes of the inverse tree are bounded by the Fibonacci numbers. -/
theorem card_preimages_le_fib : ∀ k a : ℕ, (preimages k a).card ≤ Nat.fib (k + 2)
  | 0, a => by
      have h := card_preimages_le 0 a
      rw [pow_zero] at h
      exact h
  | 1, a => by
      have h := card_preimages_le 1 a
      rw [pow_one] at h
      exact h
  | k + 2, a => by
      have h : (preimages (k + 2) a).card = (preimages (k + 1) (2 * a)).card +
          if a % 3 = 2 then (preimages (k + 1) ((2 * a - 1) / 3)).card else 0 :=
        card_preimages_succ (k + 1) a
      have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) := Nat.fib_add_two
      by_cases h3 : a % 3 = 2
      · rw [if_pos h3] at h
        have hne : ¬(2 * a) % 3 = 2 := by omega
        have h' := card_preimages_succ k (2 * a)
        rw [if_neg hne] at h'
        have b0 : (preimages k (2 * (2 * a))).card ≤ Nat.fib (k + 2) :=
          card_preimages_le_fib k (2 * (2 * a))
        have b1 : (preimages (k + 1) ((2 * a - 1) / 3)).card ≤ Nat.fib (k + 2 + 1) :=
          card_preimages_le_fib (k + 1) ((2 * a - 1) / 3)
        omega
      · rw [if_neg h3] at h
        have b2 : (preimages (k + 1) (2 * a)).card ≤ Nat.fib (k + 2 + 1) :=
          card_preimages_le_fib (k + 1) (2 * a)
        omega

theorem sum_fib_le (m : ℕ) : ∑ i ∈ range m, Nat.fib (i + 2) ≤ Nat.fib (m + 3) := by
  induction m with
  | zero =>
    rw [range_zero, sum_empty]
    exact Nat.zero_le _
  | succ m ih =>
    have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 2 + 1) := Nat.fib_add_two
    have e1 : Nat.fib (m + 1 + 3) = Nat.fib (m + 2 + 2) := rfl
    have e2 : Nat.fib (m + 3) = Nat.fib (m + 2 + 1) := rfl
    rw [sum_range_succ, e1]
    rw [e2] at ih
    omega

/-- At most `fib (k + 4)` starts reach `a` within `k` steps. -/
theorem card_reach_within_le {k a : ℕ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ i ≤ k, shortcutStep^[i] n = a) : s.card ≤ Nat.fib (k + 4) := by
  have hsub : s ⊆ (range (k + 1)).biUnion fun i => preimages i a := by
    intro n hn
    obtain ⟨i, hi, h⟩ := hs n hn
    exact mem_biUnion.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), mem_preimages.2 h⟩
  calc s.card ≤ ((range (k + 1)).biUnion fun i => preimages i a).card := card_le_card hsub
    _ ≤ ∑ i ∈ range (k + 1), (preimages i a).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), Nat.fib (i + 2) :=
        sum_le_sum fun i _ => card_preimages_le_fib i a
    _ ≤ Nat.fib (k + 1 + 3) := sum_fib_le (k + 1)
    _ = Nat.fib (k + 4) := rfl

end CollatzConjecture.PreimageFibonacciBound
