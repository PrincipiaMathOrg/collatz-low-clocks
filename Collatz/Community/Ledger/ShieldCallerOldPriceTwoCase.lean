import Mathlib
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.TransitionPredecessorPricePkg

/-! Shield Caller two-case old price (delegate lean-993b1f408e46,
source thinking-k n-23fb9fda11).

The landed `TransitionPredecessorPricePkg` assumes the hat
`old b = L * b` under Shield, which n-23fb9fda11 shows is false in
the Discounted case: Discounted `b` gives `old b = b`
(Ledger-side `Row314CostlyTerminalLift.at_discount`), while
not-Discounted plus Shield plus `b % 576 = 82` gives `old b = L * b`
(Ledger-side `at_shield`, `L = K * 2^30`). Those names are private
to the Ledger chain and inaccessible from Community imports, so
`old`, `L` and `Discounted` enter here as explicit variables and
the two case facts as explicit hypotheses. Neither the hat nor
not-Discounted is assumed.

What remains unproved / to identify concretely: instantiating
`old`, `L`, `Discounted` with the Ledger-side definitions and
discharging the two case hypotheses from `at_discount` / `at_shield`
in a Ledger-side file where they are accessible. Below is unproved;
shape A is neither excluded nor exhibited. Nothing here proves
S-cover, persistence, or Collatz. -/

namespace CollatzConjecture.ShieldCallerOldPriceTwoCase

variable {old : ℕ → ℕ} {L : ℕ} {Discounted : ℕ → Prop}

/-- Two-case old price for a Shield Caller: `old b = b` in the
Discounted case, `old b = L * b` otherwise. -/
theorem old_price_cases {b : ℕ} (hb : b % 576 = 82)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hdisc : Discounted b → old b = b)
    (hshield : ¬ Discounted b → b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b → old b = L * b) :
    old b = b ∨ old b = L * b := by
  by_cases hd : Discounted b
  · exact Or.inl (hdisc hd)
  · exact Or.inr (hshield hd hb hs)

/-- The old price never drops below `b` itself (for positive `L`). -/
theorem le_old_price {b : ℕ} (hb : b % 576 = 82)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hdisc : Discounted b → old b = b)
    (hshield : ¬ Discounted b → b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b → old b = L * b)
    (hL : 0 < L) :
    b ≤ old b := by
  rcases old_price_cases hb hs hdisc hshield with h | h
  · rw [h]
  · rw [h]; exact Nat.le_mul_of_pos_left b hL

/-- Predecessor form: any `v < b` is below the old price, with no
hat and no not-Discounted assumption. This is the
`predecessor_price_gt` conclusion with `price := old`. -/
theorem predecessor_old_price_gt {b v : ℕ}
    (ht : Row314ConditionalInterior.Transition b v)
    (hc : Row314ConditionalInterior.Caller b)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hdisc : Discounted b → old b = b)
    (hshield : ¬ Discounted b → b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b → old b = L * b)
    (hL : 0 < L)
    (hvb : v < b) :
    (old b = b ∨ old b = L * b) ∧ v < old b := by
  have hb : b % 576 = 82 :=
    TransitionPredecessorPricePkg.transition_caller_mod576 ht hc
  exact ⟨old_price_cases hb hs hdisc hshield,
    hvb.trans_le (le_old_price hb hs hdisc hshield hL)⟩

/-- Abstract-price corollary: any price identified with `old`
inherits the two cases and the predecessor bound. The
identification `price = old` is an explicit hypothesis, not
proved here. -/
theorem predecessor_price_gt_of_eq_old {price : ℕ → ℕ} {b v : ℕ}
    (ht : Row314ConditionalInterior.Transition b v)
    (hc : Row314ConditionalInterior.Caller b)
    (hs : Row314TwoFamilyIndependentFootprints.Shield b)
    (hdisc : Discounted b → old b = b)
    (hshield : ¬ Discounted b → b % 576 = 82 →
      Row314TwoFamilyIndependentFootprints.Shield b → old b = L * b)
    (hprice : price = old)
    (hL : 0 < L)
    (hvb : v < b) :
    (price b = b ∨ price b = L * b) ∧ v < price b := by
  subst hprice
  exact predecessor_old_price_gt ht hc hs hdisc hshield hL hvb

end CollatzConjecture.ShieldCallerOldPriceTwoCase
