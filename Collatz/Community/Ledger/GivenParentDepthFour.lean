import Mathlib
import Collatz.Community.Ledger.TriplingResidualShortReturn

/-! # The depth-four given-parent nodes on the row `B = 10 + 144k` (n-b7b10cd6d8)

At depth four the centre `(6B - 1) mod 81` depends on `k mod 3`. Write `k = 3m + r`.
The canonical `inverse_prefix 4 c` words are
* `r = 0`: `c = 59`, `g = 13`, `z = 5953`, `s = 32 m`;
* `r = 1`: `c = 32`, `g = 21`, `z = 825109`, `s = 11 + 32 m`;
* `r = 2`: `c = 5`, `g = 15`, `z = 1969`, `s = 22 + 32 m`.
In each case the node has an odd tower on exactly one class of `m mod 3`. -/

namespace CollatzConjecture.GivenParentDepthFour

open Function TriplingSparseWitness TriplingSparseObstruction

theorem node_r0 (m : ℕ) :
    shortcutStep^[13] (5953 + 2 ^ 13 * (32 * m)) = 6 * (10 + 144 * (3 * m)) - 1 := by
  have e := shortcutIterate_add_pow 13 5953 (32 * m)
  rw [e, show shortcutStep^[13] 5953 = 59 by decide, show shortcutSlope 13 5953 = 81 by decide]
  omega

theorem node_r1 (m : ℕ) :
    shortcutStep^[21] (825109 + 2 ^ 21 * (11 + 32 * m)) = 6 * (10 + 144 * (3 * m + 1)) - 1 := by
  have e := shortcutIterate_add_pow 21 825109 (11 + 32 * m)
  rw [e, show shortcutStep^[21] 825109 = 32 by decide,
    show shortcutSlope 21 825109 = 81 by decide]
  omega

theorem node_r2 (m : ℕ) :
    shortcutStep^[15] (1969 + 2 ^ 15 * (22 + 32 * m)) = 6 * (10 + 144 * (3 * m + 2)) - 1 := by
  have e := shortcutIterate_add_pow 15 1969 (22 + 32 * m)
  rw [e, show shortcutStep^[15] 1969 = 5 by decide, show shortcutSlope 15 1969 = 81 by decide]
  omega

theorem tower_r0 (m : ℕ) : 3 ∣ 5953 + 2 ^ 13 * (32 * m) + 1 ↔ m % 3 = 1 := by
  rw [show 5953 + 2 ^ 13 * (32 * m) + 1 = 5954 + 262144 * m by ring]; omega

theorem tower_r1 (m : ℕ) : 3 ∣ 825109 + 2 ^ 21 * (11 + 32 * m) + 1 ↔ m % 3 = 0 := by
  rw [show 825109 + 2 ^ 21 * (11 + 32 * m) + 1 = 3 * (7964594 + 22369621 * m) + m by ring,
    Nat.dvd_add_right (dvd_mul_right 3 _), Nat.dvd_iff_mod_eq_zero]

theorem tower_r2 (m : ℕ) : 3 ∣ 1969 + 2 ^ 15 * (22 + 32 * m) + 1 ↔ m % 3 = 2 := by
  rw [show 1969 + 2 ^ 15 * (22 + 32 * m) + 1 = 722866 + 1048576 * m by ring]; omega

end CollatzConjecture.GivenParentDepthFour
