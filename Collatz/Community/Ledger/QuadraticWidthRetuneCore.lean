import Mathlib
import Collatz.Community.Ledger.QuadraticWidthSurvivalCore

/- Quadratic-width survival, retune modulus slice
(part lean-8210f89b03c2).

Deepens QuadraticWidthSurvivalCore: the retune modulus
`2^15 * 3^g` has totient `2^14 * (2 * 3^(g-1))` for `g >= 1`
(unit/coset count via coprime multiplicativity), the unit density
is exactly `1/3`, and the modulus itself grows at least
exponentially in `g` while the coset loss `2^15` stays fixed, so
the relative loss `2^15 / (2^15 * 3^g) = 1 / 3^g` decays.

NOT established here: fixed affine-pair tail, WalletCyclicRuns.card
and 5049-coset identification, actual tariff, physical median, and
any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthRetuneCore

/-- Totient of the retune modulus, `g >= 1`. -/
theorem totient_retune_modulus {g : ℕ} (hg : 1 ≤ g) :
    Nat.totient (2 ^ 15 * 3 ^ g) = 2 ^ 14 * (2 * 3 ^ (g - 1)) := by
  have hcop : Nat.Coprime (2 ^ 15) (3 ^ g) := by
    apply Nat.Coprime.pow
    norm_num
  rw [Nat.totient_mul hcop,
    Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 15),
    Nat.totient_prime_pow Nat.prime_three hg]
  norm_num
  ring

/-- Unit density of the retune modulus is exactly `1/3` (`g >= 1`):
`3 * totient = modulus`. -/
theorem three_mul_totient {g : ℕ} (hg : 1 ≤ g) :
    3 * Nat.totient (2 ^ 15 * 3 ^ g) = 2 ^ 15 * 3 ^ g := by
  rw [totient_retune_modulus hg]
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  simp [pow_succ]
  ring

/-- Relative coset loss decays: `2^15 / (2^15 * 3^g) = 1 / 3^g`. -/
theorem relative_loss (g : ℕ) :
    (2 : ℝ) ^ 15 / (2 ^ 15 * 3 ^ g) = 1 / 3 ^ g := by
  field_simp

/-- Modulus growth: `2^15 * 3^g` is monotone and at least `2^15`. -/
theorem modulus_mono {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    2 ^ 15 * 3 ^ g₁ ≤ 2 ^ 15 * 3 ^ g₂ := by
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by norm_num) h

theorem modulus_ge : ∀ g : ℕ, 2 ^ 15 ≤ 2 ^ 15 * 3 ^ g := by
  intro g
  have h : 1 ≤ 3 ^ g := Nat.one_le_pow g 3 (by norm_num)
  nlinarith [h]

/-- Sanity check at `g = 1`: totient of `2^15 * 3` is `2^15`. -/
theorem example_totient :
    Nat.totient (2 ^ 15 * 3 ^ 1) = 2 ^ 15 := by
  rw [totient_retune_modulus (by norm_num)]
  norm_num

end CollatzConjecture.QuadraticWidthRetuneCore
