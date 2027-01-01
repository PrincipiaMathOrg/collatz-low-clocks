import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314Terminal19666OwnOne

/-!
# The terminal line `y = 19666 + 1259712k` as parent values, and its dead lift

`parent (68 + 4374k) = 19666 + 1259712k`, so the line is exactly the
`parent` values at indices `h = 68 + 4374k`. Those indices are never
`7 (mod 8)`, so they never enter the `h % 8 = 7` caller branch of
`Row314CostedPointed.Discounted`. On the single class `k ≡ 205 (mod 256)`
the line fails `OwnOne` (`Row314Terminal19666OwnOne.ownOne_iff`), and
since `Discounted` requires `OwnOne` (`Row314CostlyTerminalLift.Costly`),
such `y` are not `Discounted` for any tariff parameters.

The terminal bound `parent ≤ 5y` and the automatic old-cost clauses
(`notFoot` / `Floor` / `2^35·parent ≤ y`) of the source part are not
addressed here: no landed definitions of `Foot`/`Floor` for this line
were located, and `lean-215c9d9ddfaf` names no bounds interface.
-/

namespace CollatzConjecture.Row314Terminal19666PinEmber10

open Row314CommonRank (parent)
open Row314OwnTwoLift (OwnOne)

theorem parent_line (k : ℕ) : parent (68 + 4374 * k) = 19666 + 1259712 * k := by
  unfold parent
  ring

theorem parent_line_not_seven (k : ℕ) : (68 + 4374 * k) % 8 ≠ 7 := by omega

theorem ownOne_parent_line (k : ℕ) :
    OwnOne (parent (68 + 4374 * k)) ↔ k % 256 ≠ 205 := by
  rw [parent_line]
  exact Row314Terminal19666OwnOne.ownOne_iff k

theorem not_discounted_dead {s : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    {k : ℕ} (hk : k % 256 = 205) :
    ¬ Row314CostedPointed.Discounted s fee F Keep Extra (19666 + 1259712 * k) := by
  intro hit
  exact (Row314Terminal19666OwnOne.ownOne_iff k).mp hit.1 hk

theorem discounted_line_mod {s : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    {k : ℕ}
    (hit : Row314CostedPointed.Discounted s fee F Keep Extra (19666 + 1259712 * k)) :
    k % 256 ≠ 205 :=
  (Row314Terminal19666OwnOne.ownOne_iff k).mp hit.1

end CollatzConjecture.Row314Terminal19666PinEmber10
