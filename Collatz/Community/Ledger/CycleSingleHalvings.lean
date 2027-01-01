import Mathlib
import Collatz.Community.Ledger.CycleExtremeResidues

/-!
# At least `2K - S` states halve exactly once

If every count is `≥ 1`, then `S ≥ N₁ + 2(K - N₁)`, i.e. `2K ≤ S + N₁` with
`N₁ = #{x : e x = 1}`. For odd states this is `#{x : x ≡ 3 mod 4} ≥ 2K - S`.
-/

namespace CollatzConjecture.CycleSingleHalvings

open Finset

theorem two_card_le {A : Finset ℕ} {e : ℕ → ℕ} (h1 : ∀ x ∈ A, 1 ≤ e x) :
    2 * A.card ≤ ∑ x ∈ A, e x + (A.filter (fun x => e x = 1)).card := by
  rw [card_filter, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have := h1 x hx
  split_ifs with h <;> omega

theorem two_card_le_mod_four {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (hodd : ∀ x ∈ A, x % 2 = 1) :
    2 * A.card ≤ ∑ x ∈ A, e x + (A.filter (fun x => x % 4 = 3)).card := by
  have h1 : ∀ x ∈ A, 1 ≤ e x := by
    intro x hx
    have hex := he x hx
    have := hodd x hx
    have := hodd (f x) (hA x hx)
    rcases Nat.eq_zero_or_pos (e x) with h0 | h0
    · rw [h0] at hex; simp at hex; omega
    · exact h0
  have heq : A.filter (fun x => e x = 1) = A.filter (fun x => x % 4 = 3) :=
    filter_congr (fun x hx =>
      CycleExtremeResidues.count_one_iff (hodd x hx) (hodd _ (hA x hx)) (he x hx))
  rw [← heq]
  exact two_card_le h1

end CollatzConjecture.CycleSingleHalvings
