import Mathlib

/-!
# Ternary donor synchronization: residual / Laurent core

Part `lean-7c3da278cf1f`.  This file formalizes the arithmetic
interface of the binary-precision synchronization argument
(`n-0a5fc048a6`): the centered natural residual identity
`2^t * (T^t x + 1) = 3^f * (x + 1) + R` with
`R ≤ (2^(t-f) - 1) * 3^f`, the explicit Laurent power-gap
hypothesis, and the equal-clock conclusion `i = l` with the
`U` arm carrying `j` more odd departures, as conditional
interface theorems.

Explicit remaining, not proved here: the `shortcutStep`
instantiation of the residual identity, the Laurent bound
itself (kept as hypothesis), and the `StepOnS` /
`OneFamilyChainEndToEnd` link toward `noDivergentOrbit` and
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace TernarySyncCore

/-- Laurent power-gap hypothesis, kept explicit as in the
part statement. -/
def LaurentGap : Prop :=
  ∀ D d : ℕ, 2 ≤ D → 3 ^ D < 2 ^ d →
    3 ^ D ≤ (2 ^ d - 3 ^ D) * 2 ^ D

/-- Donor definition arithmetic: `V = 3^j * (U+1) - 1` gives
`V + 1 = 3^j * (U+1)` for `j ≥ 1`. -/
theorem donor_succ {U j : ℕ} (hj : 1 ≤ j) :
    (3 ^ j * (U + 1) - 1) + 1 = 3 ^ j * (U + 1) := by
  have h : 0 < 3 ^ j * (U + 1) := by positivity
  omega

/-- Centered residual bound interface: from the residual
identity and its bound, the scaled endpoint is sandwiched. -/
theorem residual_sandwich {t f x Tx R : ℕ}
    (hid : 2 ^ t * (Tx + 1) = 3 ^ f * (x + 1) + R)
    (hR : R ≤ (2 ^ (t - f) - 1) * 3 ^ f) :
    3 ^ f * (x + 1) ≤ 2 ^ t * (Tx + 1) ∧
      2 ^ t * (Tx + 1) ≤
        3 ^ f * (x + 1) + (2 ^ (t - f) - 1) * 3 ^ f := by
  constructor <;> omega

/-- Equal-clock interface: if the residual comparison forces
both `i ≤ l` and `l ≤ i`, then `i = l`; the odd-departure
difference is then exactly the donor exponent `j`. -/
theorem equal_clock {i l j fU fV : ℕ}
    (h1 : i ≤ l) (h2 : l ≤ i) (hf : fU = fV + j) :
    i = l ∧ fU - fV = j := by
  constructor
  · omega
  · omega

/-- Binary-precision window: `2 ^ max i l ≤ U + 1` bounds
both clocks individually. -/
theorem window_bounds {U i l : ℕ}
    (h : 2 ^ max i l ≤ U + 1) :
    2 ^ i ≤ U + 1 ∧ 2 ^ l ≤ U + 1 := by
  constructor
  · exact le_trans (Nat.pow_le_pow_right (by norm_num)
      (le_max_left i l)) h
  · exact le_trans (Nat.pow_le_pow_right (by norm_num)
      (le_max_right i l)) h

/-- Power-gap consequence: under the Laurent hypothesis, a
strict power inequality `3^D < 2^d` with `D ≥ 2` cannot be
too tight. -/
theorem gap_not_tight (hL : LaurentGap) {D d : ℕ}
    (hD : 2 ≤ D) (h : 3 ^ D < 2 ^ d) :
    3 ^ D ≤ (2 ^ d - 3 ^ D) * 2 ^ D :=
  hL D d hD h

/-- Odd-departure count is at most the clock length. -/
theorem departures_le_clock {f t : ℕ} (h : f ≤ t) :
    t - f + f = t := by omega

end TernarySyncCore
