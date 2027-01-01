import Mathlib
import Collatz.Community.Ledger.RowSum
import Collatz.Community.Ledger.SmallReach

/-!
# Non-reaching restarts pay the row cost at every length

For `r ≥ 1` with `T^t r ≠ 1` for all `t` (`T = shortcutStep`), `SmallReach.avoid_small` gives
`T^t r ≥ 16` for all `t`, so every row bound applies at every length.

* `nonreach_linear`: `619 (ℓ + 4) ≤ 1000 J_ℓ(r) + 619 L` for every `ℓ`, if `r ≤ 2^L`.
* `nonreach_row`: `76640 m + 99040 - 24760 L ≤ 1000 P(r, m)` for every `m ≥ 1`.
* `nonreach_count`: for a finset `s` of non-reaching restarts `r_i ≤ 2^L` and one common
  block count `m ≥ 1`, if `∑_i P(r_i, m) ≤ B` then
  `#s · (76640 m + 99040 - 24760 L) ≤ 1000 B`.

`nonreach_count` is the §4 "count only rows surviving the whole window" form of
n-a9bd8a5d1a: an upper estimate `B` on the signed block sum over the violators alone bounds
their number by `1000 B / (76640 m - 24760 L)`. With `m = ⌊N/64⌋ ≍ M` and `L = log₂ R`, a
bound `B = o(Q M)` gives `#violators = o(Q)`.
-/

namespace CollatzConjecture.NonreachRow


open Finset CollatzConjecture.SignedPrefixGate

theorem nonreach_linear {r L : ℕ} (hr : 1 ≤ r) (h : ∀ t, shortcutStep^[t] r ≠ 1)
    (hz : r ≤ 2 ^ L) (ℓ : ℕ) : 619 * (ℓ + 4) ≤ 1000 * oddCount ℓ r + 619 * L :=
  RowExcess.survive_linear (fun i _ => SmallReach.avoid_small hr h i) hz

theorem nonreach_row {r L m : ℕ} (hr : 1 ≤ r) (h : ∀ t, shortcutStep^[t] r ≠ 1)
    (hz : r ≤ 2 ^ L) (hm : 0 < m) :
    (76640 * m + 99040 : ℤ) - 24760 * L ≤ 1000 * RowSum.P r m :=
  RowQuadratic.row_quadratic hm (fun i _ => SmallReach.avoid_small hr h i) hz

theorem nonreach_count {ι : Type*} (s : Finset ι) (r : ι → ℕ) (L m : ℕ) (B : ℤ)
    (hr : ∀ i ∈ s, 1 ≤ r i) (h : ∀ i ∈ s, ∀ t, shortcutStep^[t] (r i) ≠ 1)
    (hz : ∀ i ∈ s, r i ≤ 2 ^ L) (hm : 0 < m) (hB : ∑ i ∈ s, RowSum.P (r i) m ≤ B) :
    (s.card : ℤ) * ((76640 * m + 99040 : ℤ) - 24760 * L) ≤ 1000 * B := by
  have h1 : ∑ i ∈ s, ((76640 * m + 99040 : ℤ) - 24760 * L) ≤
      ∑ i ∈ s, 1000 * RowSum.P (r i) m :=
    sum_le_sum fun i hi => nonreach_row (hr i hi) (h i hi) (hz i hi) hm
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
  linarith

end CollatzConjecture.NonreachRow
