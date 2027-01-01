import Mathlib
import Collatz.Community.Ledger.OrbitMinRecord

/-!
# Exact descent criterion beyond `8^t`

`T = shortcutStep`, `J = oddCount t x`. For `8^t ≤ x`: `T^t x < x ↔ 3^J < 2^t`.
So for large `x` whether the orbit is below `x` at time `t` depends only on `x mod 2^t`
(Terras' coefficient stopping time, with the explicit threshold `8^t`).
-/

namespace CollatzConjecture.DescentIff

open Function CollatzConjecture.SignedPrefixGate

theorem light_of_below {t x : ℕ} (h : shortcutStep^[t] x < x) : 3 ^ (oddCount t x) < 2 ^ t := by
  have L := OrbitMinRecord.lower t x
  have h2 : 2 ^ t * shortcutStep^[t] x < 2 ^ t * x :=
    Nat.mul_lt_mul_of_pos_left h (by positivity)
  have h3 : 3 ^ (oddCount t x) * x < 2 ^ t * x := lt_of_le_of_lt L h2
  exact Nat.lt_of_mul_lt_mul_right h3

theorem below_iff {t x : ℕ} (hx : 8 ^ t ≤ x) :
    shortcutStep^[t] x < x ↔ 3 ^ (oddCount t x) < 2 ^ t :=
  ⟨light_of_below, fun h => LeastEscaperPrefix.descent t x h hx⟩

/-- Below-ness at time `t` is a function of the residue mod `2^t`, for starts `≥ 8^t`. -/
theorem below_iff_mod {t x y : ℕ} (hx : 8 ^ t ≤ x) (hy : 8 ^ t ≤ y) (hm : x % 2 ^ t = y % 2 ^ t) :
    shortcutStep^[t] x < x ↔ shortcutStep^[t] y < y := by
  rw [below_iff hx, below_iff hy, ← ShortWordCollision.oddCount_mod t x,
    ← ShortWordCollision.oddCount_mod t y, hm]

end CollatzConjecture.DescentIff
