import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingExactRange

/-!
# Sibling exact range all `P ≥ 8`, OPTIMAL hypothesis form

Part lean-d8a3cec359cd. Thin wrapper around the landed
`SiblingExactRange.exact_range` (sha 7315fb792c93, 0 sorry), which proves
the same `-wminus ≤ w ≤ wplus` range from `(Hpos)`/`(Hneg)` in `a ≥ 2`
form. This part's hypotheses (no `a ≥ 2` restriction, plus `(Hopp)`)
imply those; `(Hopp)` is not needed. No Step/S claim; `(Hpos)`/`(Hneg)`
themselves and the clock-to-Step bridge remain open.
-/

namespace SiblingExactRangeOptimal

open SiblingClockParametric

theorem exact_range_optimal (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a)
    (_Hopp : ∀ a t : ℕ, ((2 : ℤ) ^ t - 3 ^ a = 7 → a = 2) ∧
      ((2 : ℤ) ^ t - 3 ^ a = 13 → a = 5)) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (fun a t _ ha3 ha5 hlt => Hpos a t ha3 ha5 hlt)
    (fun a t _ ha2 ha3 ha4 hlt => Hneg a t ha2 ha3 ha4 hlt)

end SiblingExactRangeOptimal
