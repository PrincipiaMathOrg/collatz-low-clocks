import Mathlib

/-!
# 18-trit paired inverse return alphabet: abstract core

Part `lean-103dd4f523d4`.  Abstract alphabet/density core:
`3^18 = 387420489`, `190` extra classes are a small fraction,
`26 + 4 = 30` trit reset, gain-density formula as a rational
identity, prefix-free Kraft sum bound for uniform depth, and
strict repeated repayment: if each return strictly decreases a
natural price, only finitely many returns occur (well-founded).

Explicit remaining, not proved here: +8 word-pair transfer,
certificate checker, 190 prefix-free classes themselves, 18-block
histogram, slope drift, entropy, physical reset instantiation,
toward `noDivergentOrbit` / `noNontrivialCycle`.
Collatz is not proved.
-/

namespace TritAlphabetCore

/-- Alphabet size arithmetic. -/
theorem alphabet_arith :
    3 ^ 18 = 387420489 ∧ 26 + 4 = 30 ∧ 190 < 3 ^ 18 ∧
      (190 : ℚ) / 3 ^ 18 < 1 / 1000000 := by
  norm_num

/-- Finite gain-density formula: density of `g` gained classes
among `n` total, scaled. -/
theorem gain_density (g n : ℚ) (hn : n ≠ 0) :
    g / n * n = g := by
  field_simp

/-- Kraft bound at uniform depth: `m` codewords of depth `d`
over a ternary alphabet with `m ≤ 3^d` have Kraft sum `≤ 1`. -/
theorem kraft_uniform {m d : ℕ} (hm : m ≤ 3 ^ d) :
    (m : ℚ) / 3 ^ d ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast hm

/-- Strict repeated repayment terminates: a strictly decreasing
sequence of natural prices cannot be infinite. -/
theorem strict_repayment_finite {price : ℕ → ℕ}
    (hdec : ∀ n, price (n + 1) < price n) : False := by
  have h : ∀ n, price n + n ≤ price 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hdec k
      omega
  have := h (price 0 + 1)
  omega

/-- Paired alphabet: pairs of 18-trit blocks number `(3^18)^2`. -/
theorem paired_count : (3 ^ 18) * (3 ^ 18) = 3 ^ 36 := by
  rw [← pow_add]

end TritAlphabetCore
