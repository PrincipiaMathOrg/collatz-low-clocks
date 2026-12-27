import Mathlib
import Collatz.Community.Ledger.CycleExtremeResidues
import Collatz.Community.Ledger.CountResidueEight
import Collatz.Community.Ledger.CycleSlopeBelowTwo

/-!
# Residue balance in a nontrivial cycle

For odd states with `3x+1 = 2^(e x) f x`: `e x + [x ≡ 3 (4)] ≥ 2 + [x ≡ 5 (8)]`
(`e = 1 ⇔ x ≡ 3 (4)`, `e ≥ 3 ⇔ x ≡ 5 (8)`). Summing,
`S + #{x ≡ 3 (4)} ≥ 2K + #{x ≡ 5 (8)}`; with `S < 2K` (`CycleSlopeBelowTwo`):
`#{x ≡ 5 (8)} < #{x ≡ 3 (4)}` in every nontrivial cycle.
-/

namespace CollatzConjecture.CycleResidueBalance

open Finset

theorem pointwise {x y e : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 3 * x + 1 = 2 ^ e * y) :
    2 + (if x % 8 = 5 then 1 else 0) ≤ e + (if x % 4 = 3 then 1 else 0) := by
  have h1 := CycleExtremeResidues.count_one_iff hx hy h
  have h3 := CountResidueEight.count_ge_three_iff hx hy h
  have h0 : e ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; omega
  split_ifs with ha hb hb <;> omega

theorem sum_bound {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) (hodd : ∀ x ∈ A, x % 2 = 1) :
    2 * A.card + (A.filter (fun x => x % 8 = 5)).card ≤
      ∑ x ∈ A, e x + (A.filter (fun x => x % 4 = 3)).card := by
  rw [card_filter, card_filter, card_eq_sum_ones, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have := pointwise (hodd x hx) (hodd _ (hA x hx)) (he x hx)
  simpa using this

theorem balance {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hbig : ∃ x ∈ A, 1 < x) :
    (A.filter (fun x => x % 8 = 5)).card < (A.filter (fun x => x % 4 = 3)).card := by
  have h1 := sum_bound hA he hodd
  have h2 := CycleSlopeBelowTwo.slope_lt_two hA injA he
    (fun x hx => by have := hodd x hx; omega) hbig
  omega

end CollatzConjecture.CycleResidueBalance
