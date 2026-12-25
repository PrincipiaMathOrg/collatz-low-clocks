import Mathlib
import Collatz.Community.Ledger.AffineOddCount

/-!
# Parity-bijection tail: few residues with at least 60% odd departures

For assignment D of n-a9bd8a5d1a (short words): among `2^ℓ` consecutive terms `x + y t`
(`y` odd), at most `(3125/108)^(ℓ/5) < 2^(0.9711 ℓ)` have at least `3ℓ/5` odd letters in their
first `ℓ` shortcut steps (`ℓ = 5q`). This is the bound `2^{H₂(0.6) ℓ}` of the brief in exact
integer form (`(3125/108)^(1/5) = 1.9601…`, `2^{H₂(0.6)} = 1.9601…`).
-/

namespace CollatzConjecture.OddHeavyTail

open Finset CollatzConjecture.SignedPrefixGate

/-- Chernoff in integers: `108^q · ∑_{a ≥ 3q} C(5q, a) ≤ 3125^q`. -/
theorem binom_tail (q : ℕ) :
    108 ^ q * ∑ a ∈ Ico (3 * q) (5 * q + 1), (5 * q).choose a ≤ 3125 ^ q := by
  have h1 : ∑ a ∈ range (5 * q + 1), 3 ^ a * 2 ^ (5 * q - a) * (5 * q).choose a =
      3125 ^ q := by
    have e := add_pow (3 : ℕ) 2 (5 * q)
    simp only [Nat.cast_id] at e
    rw [← e, show (3 + 2 : ℕ) = 5 by norm_num, pow_mul]; norm_num
  have h108 : (108 : ℕ) ^ q = 3 ^ (3 * q) * 2 ^ (2 * q) := by
    rw [show (108 : ℕ) = 3 ^ 3 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
  have term : ∀ a ∈ Ico (3 * q) (5 * q + 1),
      108 ^ q * (5 * q).choose a ≤ 3 ^ a * 2 ^ (5 * q - a) * (5 * q).choose a := by
    intro a ha
    rw [mem_Ico] at ha
    obtain ⟨b, rfl⟩ : ∃ b, a = 3 * q + b := ⟨a - 3 * q, by omega⟩
    refine Nat.mul_le_mul_right _ ?_
    have e : 5 * q - (3 * q + b) = 2 * q - b := by omega
    rw [h108, e, pow_add, show 2 ^ (2 * q) = 2 ^ (2 * q - b) * 2 ^ b by
      rw [← pow_add]; congr 1; omega]
    have : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
    calc 3 ^ (3 * q) * (2 ^ (2 * q - b) * 2 ^ b)
        ≤ 3 ^ (3 * q) * (2 ^ (2 * q - b) * 3 ^ b) := by gcongr
      _ = 3 ^ (3 * q) * 3 ^ b * 2 ^ (2 * q - b) := by ring
  calc 108 ^ q * ∑ a ∈ Ico (3 * q) (5 * q + 1), (5 * q).choose a
      = ∑ a ∈ Ico (3 * q) (5 * q + 1), 108 ^ q * (5 * q).choose a := by rw [mul_sum]
    _ ≤ ∑ a ∈ Ico (3 * q) (5 * q + 1), 3 ^ a * 2 ^ (5 * q - a) * (5 * q).choose a :=
        sum_le_sum term
    _ ≤ ∑ a ∈ range (5 * q + 1), 3 ^ a * 2 ^ (5 * q - a) * (5 * q).choose a := by
        apply sum_le_sum_of_subset
        intro a ha; rw [mem_Ico] at ha; rw [mem_range]; omega
    _ = 3125 ^ q := h1

/-- **Odd-heavy residues are few.** For `y` odd and any `x`, `u`: at most `(3125/108)^q` of
the `t ∈ [u, u + 2^(5q))` have at least `3q` odd letters among the first `5q` steps of
`x + y t`. -/
theorem odd_heavy_count (q x y u : ℕ) (hy : y % 2 = 1) :
    108 ^ q * ((Ico u (u + 2 ^ (5 * q))).filter
      (fun t => 3 * q ≤ oddCount (5 * q) (x + y * t))).card ≤ 3125 ^ q := by
  set s := (Ico u (u + 2 ^ (5 * q))).filter (fun t => 3 * q ≤ oddCount (5 * q) (x + y * t))
  have hmaps : ∀ t ∈ s, oddCount (5 * q) (x + y * t) ∈ Ico (3 * q) (5 * q + 1) := by
    intro t ht
    have h1 := (mem_filter.mp ht).2
    have h2 := oddCount_le (5 * q) (x + y * t)
    rw [mem_Ico]; omega
  rw [card_eq_sum_card_fiberwise hmaps]
  have fib : ∀ a ∈ Ico (3 * q) (5 * q + 1),
      (s.filter (fun t => oddCount (5 * q) (x + y * t) = a)).card = (5 * q).choose a := by
    intro a ha
    rw [mem_Ico] at ha
    rw [← AffineOddCount.exact_count_window (5 * q) x y u a hy, filter_filter]
    congr 1
    apply filter_congr
    intro t _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [sum_congr rfl fib]
  exact binom_tail q

end CollatzConjecture.OddHeavyTail
