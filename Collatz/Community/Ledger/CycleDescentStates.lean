import Mathlib
import Collatz.Community.Ledger.CycleSlopeBelowTwo

/-!
# How many odd states of a cycle halve more than once

If every count is `≥ 1`, the number `N` of states with `e ≥ 2` satisfies `K + N ≤ S`.
For a nontrivial cycle (`S < 2K`, `CycleSlopeBelowTwo`) this gives `N < K`, so at least
`2K - S > 0` states halve exactly once; and `N ≥ 1` since `3^K < 2^S` forces `S > K`.
-/

namespace CollatzConjecture.CycleDescentStates

open Finset

theorem card_add_le_sum {A : Finset ℕ} {e : ℕ → ℕ} (h1 : ∀ x ∈ A, 1 ≤ e x) :
    A.card + (A.filter (fun x => 2 ≤ e x)).card ≤ ∑ x ∈ A, e x := by
  rw [card_filter, card_eq_sum_ones, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have := h1 x hx
  split_ifs with h <;> omega

theorem descents_lt_card {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hbig : ∃ x ∈ A, 1 < x) :
    (A.filter (fun x => 2 ≤ e x)).card < A.card := by
  have h1 : ∀ x ∈ A, 1 ≤ e x := by
    intro x hx
    have hex := he x hx
    have := hodd x hx
    have := hodd (f x) (hA x hx)
    rcases Nat.eq_zero_or_pos (e x) with h0 | h0
    · rw [h0] at hex; simp at hex; omega
    · exact h0
  have hS := CycleSlopeBelowTwo.slope_lt_two hA injA he
    (fun x hx => by have := hodd x hx; omega) hbig
  have := card_add_le_sum h1
  omega

end CollatzConjecture.CycleDescentStates
