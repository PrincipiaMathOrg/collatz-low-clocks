import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.Shield2526PriceKill

/-- Owner line from n-c7f442c6a1. -/
def owner (t : Nat) : Nat := 23186861362 + 36691771392 * t

/-- Buyer line `C = 82944 * O + 75538`. -/
def buyer (t : Nat) : Nat := 82944 * owner t + 75538

theorem owner_pos (t : Nat) : 0 < owner t := by
  unfold owner; omega

theorem buyer_pos (t : Nat) : 0 < buyer t := by
  unfold buyer; have := owner_pos t; omega

/-- Exact price-kill inequality: with fee `2^65` on the owner and fee
`2^30` on the Shield buyer, `414000 * stock buyer < stock owner`,
where `stock x = fee * x`.  Hence the stock ratio exceeds `414000`. -/
theorem price_kill (t : Nat) :
    414000 * (2 ^ 30 * buyer t) < 2 ^ 65 * owner t := by
  unfold buyer owner
  nlinarith [Nat.zero_le t]

/-- In particular the Costly comparison `stock owner ≤ stock buyer` fails. -/
theorem not_stock_owner_le_stock_buyer (t : Nat) :
    ¬ 2 ^ 65 * owner t ≤ 2 ^ 30 * buyer t := by
  have h := price_kill t
  have hb : 0 < 2 ^ 30 * buyer t := by
    have := buyer_pos t; positivity
  omega

/-- Abstract fee form: any owner/buyer pair on the same affine relation
with those fees satisfies the same strict ratio bound, provided the
owner is at least the concrete intercept.  This isolates exactly which
inputs the arithmetic uses; sole-owner, no-Floor, and Shield-fee facts
remain explicit hypotheses at any application site. -/
theorem price_kill_of_relation {O C : Nat}
    (hC : C = 82944 * O + 75538) (hO : 23186861362 ≤ O) :
    414000 * (2 ^ 30 * C) < 2 ^ 65 * O := by
  subst hC
  nlinarith [hO]

end CollatzConjecture.Shield2526PriceKill
