import Collatz.Community.Ledger.TwoEndpointSeedInvariant

-- Exact least number of affine donor formulas, finite menu
-- (abstract core). Primitive-slope invariance under removing
-- twos and threes, and least-count equality from matching
-- upper/lower bounds. WalletSharedGate / tariff identification
-- are explicit caller hypotheses, NOT claimed. Row-314
-- callbacks and both open steps remain open. Collatz not proved.

namespace CollatzConjecture.AffineDonorFormulaCount

/-- Removing twos and threes: caller primitive function with
the two invariance laws. -/
theorem primitive_mul_two_pow_three_pow {prim : ℕ → ℕ}
    (h2 : ∀ s, prim (2 * s) = prim s)
    (h3 : ∀ s, prim (3 * s) = prim s) (a b s : ℕ) :
    prim (2 ^ a * 3 ^ b * s) = prim s := by
  induction a with
  | zero =>
    induction b with
    | zero => simp
    | succ k ih =>
      have : 2 ^ 0 * 3 ^ (k + 1) * s = 3 * (2 ^ 0 * 3 ^ k * s) := by ring
      rw [this, h3, ih]
  | succ k ih =>
    have : 2 ^ (k + 1) * 3 ^ b * s = 2 * (2 ^ k * 3 ^ b * s) := by ring
    rw [this, h2, ih]

/-- Least-count equality from matching bounds: an upper bound
(one formula per distinct primitive class, caller) and a lower
bound (injection, caller) force exact equality. -/
theorem least_eq_of_bounds {least distinct : ℕ}
    (upper : least ≤ distinct) (lower : distinct ≤ least) :
    least = distinct := le_antisymm upper lower

/-- Distinct primitives are unchanged when every slope is
scaled by powers of two and three (caller list interface). -/
theorem distinct_invariant {prim : ℕ → ℕ} {s a b : ℕ}
    (h2 : ∀ x, prim (2 * x) = prim x)
    (h3 : ∀ x, prim (3 * x) = prim x) :
    prim (2 ^ a * 3 ^ b * s) = prim s :=
  primitive_mul_two_pow_three_pow h2 h3 a b s

/-- Two fixed-clock contacts: pair count arithmetic. -/
theorem two_contacts (n : ℕ) : 2 * n = n + n := by ring

end CollatzConjecture.AffineDonorFormulaCount
