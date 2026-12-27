import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Children of `a` and siblings on the doubling ray of 1 (lean-862d4feab127)

The `collatzStep` preimages of `a` are `2a`, and also `(a-1)/3` exactly when `a ≡ 4 (mod 6)`.
On the doubling ray `a_k = 2^k`, the odd sibling exists iff `k` is even and `k ≥ 2`.
-/

namespace CollatzConjecture.DoublingRaySibling


open CollatzConjecture

theorem collatzStep_eq_iff (x a : ℕ) :
    collatzStep x = a ↔ x = 2 * a ∨ (a % 6 = 4 ∧ 3 * x + 1 = a) := by
  rcases Nat.even_or_odd x with h | h
  · have h2 : x % 2 = 0 := Nat.even_iff.1 h
    simp only [collatzStep, h, if_true]
    omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.1 h
    have hne : ¬ Even x := Nat.not_even_iff_odd.2 h
    simp only [collatzStep, hne, if_false]
    omega

/-- `a` has an odd child iff `a ≡ 4 (mod 6)`. -/
theorem odd_child_iff (a : ℕ) : (∃ x, x % 2 = 1 ∧ collatzStep x = a) ↔ a % 6 = 4 := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases (collatzStep_eq_iff x a).1 h with h | h <;> omega
  · intro h
    refine ⟨(a - 1) / 3, by omega, (collatzStep_eq_iff _ a).2 (Or.inr ⟨h, by omega⟩)⟩

theorem pow_two_mod_six (k : ℕ) : 2 ^ (2 * k + 2) % 6 = 4 ∧ 2 ^ (2 * k + 1) % 6 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring,
      show 2 ^ (2 * k + 2 + 2) = 2 ^ (2 * k + 2) * 4 by rw [pow_add]; norm_num,
      show 2 ^ (2 * k + 1 + 2) = 2 ^ (2 * k + 1) * 4 by rw [pow_add]; norm_num]
    omega

/-- Sibling on the doubling ray of `1`: `2^k ≡ 4 (mod 6)` iff `k` is even and positive. -/
theorem pow_two_mod_six_eq_four_iff (k : ℕ) : 2 ^ k % 6 = 4 ↔ k ≠ 0 ∧ k % 2 = 0 := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rcases n with _ | n
    · simp
    · have := (pow_two_mod_six n).1
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]; omega
  · have := (pow_two_mod_six n).2; omega

end CollatzConjecture.DoublingRaySibling
