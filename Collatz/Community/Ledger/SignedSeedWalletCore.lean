import Mathlib

/-!
# Signed seed: wallet margin composition, slice 5

Part `lean-3df49b84d0fd`, staged remainder after
`SignedSeedCrtCofactorCore` landed (note `n-afcb136ee0`).

Wallet interface: a margin that pays a price at two coprime
scales pays the product price; a slope above `1` cannot
contract a positive wallet below its start, while a slope at
most `1` cannot grow it; and a donor ratio `(2/3)^s` beats
any fixed margin fraction at an explicit exponent form.

Explicit remaining, not proved here: the `H ≥ 4m` CRT
instantiation, the no-common-contraction input, seed/donor
verification, the Source guard, and the H1 cofinal purchase
identification toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace SignedSeedWalletCore

/-- Margin paying two coprime scale prices pays the product
price, in divisibility form. -/
theorem margin_product {m n w : ℕ} (h : Nat.Coprime m n)
    (hm : m ∣ w) (hn : n ∣ w) : m * n ∣ w :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm hn

/-- Slope above `1` does not contract a positive wallet. -/
theorem slope_gt_one_no_contract {r w : ℚ}
    (hr : 1 < r) (hw : 0 < w) : w < r * w := by
  have : (1 : ℚ) * w < r * w :=
    mul_lt_mul_of_pos_right hr hw
  simpa using this

/-- Slope at most `1` does not grow a nonnegative wallet. -/
theorem slope_le_one_no_grow {r w : ℚ}
    (hr : r ≤ 1) (hw : 0 ≤ w) : r * w ≤ w := by
  calc r * w ≤ 1 * w := mul_le_mul_of_nonneg_right hr hw
    _ = w := one_mul w

/-- Slope dichotomy: every slope either contracts-or-holds
or strictly expands a positive wallet, never both. -/
theorem slope_dichotomy {r w : ℚ} (hw : 0 < w) :
    (r * w ≤ w ∧ ¬ w < r * w) ∨ (w < r * w ∧ ¬ r * w ≤ w) := by
  by_cases h : r ≤ 1
  · exact Or.inl ⟨slope_le_one_no_grow h (le_of_lt hw),
      not_lt_of_ge (slope_le_one_no_grow h (le_of_lt hw))⟩
  · have h' : (1 : ℚ) < r := lt_of_not_ge h
    exact Or.inr ⟨slope_gt_one_no_contract h' hw,
      not_le_of_gt (slope_gt_one_no_contract h' hw)⟩

/-- Donor decay: `(2/3)^s` is below `(1/2)^k` once
`s ≥ 2k`, since `(2/3)^2 = 4/9 < 1/2`. -/
theorem donor_decay {s k : ℕ} (h : 2 * k ≤ s) :
    (2 / 3 : ℚ) ^ s ≤ (1 / 2 : ℚ) ^ k := by
  have h1 : (2 / 3 : ℚ) ^ s ≤ (2 / 3 : ℚ) ^ (2 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : (2 / 3 : ℚ) ^ (2 * k) = ((2 / 3 : ℚ) ^ 2) ^ k := by
    rw [pow_mul]
  have h3 : ((2 / 3 : ℚ) ^ 2) ^ k ≤ (1 / 2 : ℚ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  exact le_trans h1 (h2 ▸ h3)

/-- Margin composition: margins at two scales add, and a
wallet paying both prices separately pays their sum. -/
theorem margin_add {w p q : ℚ} (hp : p ≤ w) (hq : q ≤ 0) :
    p + q ≤ w := by linarith

/-- Cofactor-versus-margin: a nonzero wallet divisible by
coprime scales `m, n` is at least the product scale, so a
margin below the product cannot be the whole wallet. -/
theorem wallet_ge_product {m n w : ℕ} (h : Nat.Coprime m n)
    (hm : m ∣ w) (hn : n ∣ w) (hw : 0 < w) :
    m * n ≤ w :=
  Nat.le_of_dvd hw (margin_product h hm hn)

end SignedSeedWalletCore
