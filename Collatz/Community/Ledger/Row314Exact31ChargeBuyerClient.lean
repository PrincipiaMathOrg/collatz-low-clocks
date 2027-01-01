import Collatz.Community.Ledger.Row314Exact31ChargeBuyer

namespace CollatzConjecture.Row314Exact31ChargeBuyerClient

/-- The weight-four coefficient at the original physical buyer degree pays the
last direct donor class in the complete 3 modulo 27 dispatch table. -/
theorem original (t : ℕ)
    (reading : Row314CofactorCharge.reading 4036138705162619529490 39 21 37778079 0 16
      (4036138705162619529490+5750639988671212683264*t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (4036138705162619529490+5750639988671212683264*t)) :
    ThreeLowPairRank.Q P (4036138705162619529490+5750639988671212683264*t) :=
  Row314Exact31ChargeBuyer.last_original t reading inv prior

#print axioms original
end CollatzConjecture.Row314Exact31ChargeBuyerClient
