import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRange

/-!
# Sibling exact range all `P ≥ 8` from the gap hypotheses `(Hpos)`/`(Hneg)`

Part `lean-07f4b3a899ef`, paper notes `n-4bae218a25` / `n-b8ef6c67a4`.
For a sibling clock tuple with `P ≥ 8`, conditional on the explicit
gap hypotheses

* `(Hpos) : ∀ a t, a ≠ 2 → a ≠ 3 → a ≠ 5 → 3^a < 2^t →
    6 * 3^a < (2^t - 3^a) * 2^a`,
* `(Hneg) : ∀ a t, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 7 → 2^t < 3^a →
    13 * 3^a < (3^a - 2^t) * 2^a`,

and `(Hopp)` (opposite `E ∈ {7, 13}` only at `a = 2` resp. `a = 5`,
for `a ≥ 2`), we prove `-wminus ≤ w ≤ wplus` with
`wplus = (19 * 2^(P-3) + 229) / 13` and
`wminus = (5 * 2^(P-2) + 55) / 17` (natural division).

The landed `SiblingExactRange.exact_range` already proves this range
from the weaker constants `416/171` (positive) and `272/45`
(negative), with exception sets `{3, 5}` / `{2, 3, 4}` and no
`(Hopp)` at all (cf. note `n-a29b310005`: `(Hopp)` is redundant).
This file is the adapter: `(Hpos)` implies the landed positive
hypothesis since `416 < 171 * 6`, the extra case `a = 2` being finite
(`t ≥ 4`, so `E ≥ 7` and `416 * 9 = 3744 < 4788 = 171 * 7 * 4`);
`(Hneg)` implies the landed negative hypothesis since
`272 < 45 * 13`, the extra case `a = 7` being finite (`t ≤ 11`, so
`D ≥ 139` and `272 * 3^7 = 594864 < 800640 = 45 * 139 * 128`).
`(Hpos)`/`(Hneg)` themselves (discharged outside Lean only via the
external Rhin hypothesis plus a finite check, `n-4bae218a25`), the
clock-to-Step bridge, `Q(B)`, ChartAsk and both Row314 callbacks
remain open.  No Step/S claim.
-/

namespace SiblingExactRangeGapHypotheses

open SiblingClockParametric

/-- `(Hpos)` (constant `6`, exceptions `{2, 3, 5}`) implies the landed
positive hypothesis (constant `416/171`, exceptions `{3, 5}`). -/
theorem hpos_landed
    (Hpos : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      6 * 3 ^ a < (2 ^ t - 3 ^ a) * 2 ^ a) :
    ∀ a t : ℕ, 2 ≤ a → a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by
  intro a t ha2 ha3 ha5 hlt
  by_cases ha : a = 2
  · subst ha
    have ht : 4 ≤ t := by
      by_contra h
      push Not at h
      interval_cases t <;> norm_num at hlt
    have h16 : 16 ≤ 2 ^ t := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    norm_num
    omega
  · have h := Hpos a t ha ha3 ha5 hlt
    have h171 := Nat.mul_lt_mul_of_pos_left h (show 0 < 171 by norm_num)
    have hpos3 : 0 < 3 ^ a := by positivity
    nlinarith [h171, hpos3]

/-- `(Hneg)` (constant `13`, exceptions `{2, 3, 4, 7}`) implies the
landed negative hypothesis (constant `272/45`, exceptions
`{2, 3, 4}`). -/
theorem hneg_landed
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 7 → 2 ^ t < 3 ^ a →
      13 * 3 ^ a < (3 ^ a - 2 ^ t) * 2 ^ a) :
    ∀ a t : ℕ, 2 ≤ a → a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by
  intro a t ha2 ha2' ha3 ha4 hlt
  by_cases ha : a = 7
  · subst ha
    have ht : t ≤ 11 := by
      by_contra h
      push Not at h
      have h4096 : 4096 ≤ 2 ^ t := by
        calc 4096 = 2 ^ 12 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h
      norm_num at hlt
      omega
    have h2048 : 2 ^ t ≤ 2048 := by
      calc 2 ^ t ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) ht
        _ = 2048 := by norm_num
    norm_num
    omega
  · have h := Hneg a t ha2' ha3 ha4 ha hlt
    have h45 := Nat.mul_lt_mul_of_pos_left h (show 0 < 45 by norm_num)
    have hpos3 : 0 < 3 ^ a := by positivity
    nlinarith [h45, hpos3]

/-- Main assembly: `-wminus ≤ w ≤ wplus` for all `P ≥ 8`, conditional
on `(Hpos)`, `(Hneg)` and `(Hopp)` as stated in the part.  `(Hopp)`
is in fact unused: the landed exact range needs no opposite-case
enumeration. -/
theorem exact_range_gap (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (Hpos : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      6 * 3 ^ a < (2 ^ t - 3 ^ a) * 2 ^ a)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 7 → 2 ^ t < 3 ^ a →
      13 * 3 ^ a < (3 ^ a - 2 ^ t) * 2 ^ a)
    (_Hopp : (∀ a t : ℕ, 2 ≤ a → 2 ^ t - 3 ^ a = 7 → a = 2) ∧
      (∀ a t : ℕ, 2 ≤ a → 2 ^ t - 3 ^ a = 13 → a = 5)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (hpos_landed Hpos) (hneg_landed Hneg)

end SiblingExactRangeGapHypotheses
