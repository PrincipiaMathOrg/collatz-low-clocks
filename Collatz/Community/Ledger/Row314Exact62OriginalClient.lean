import Collatz.Community.Ledger.Row314Exact62Original

namespace CollatzConjecture.Row314Exact62OriginalClient
open Row314Exact62Original (stock)
open Row314CommonRank (Below parent Paid)

theorem consume (grant : ∀ {h t : ℕ},
    parent h=675946192951985873460479794+1115404073787878720894140416*t →
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (82+576*(17750879242396777035+2^64*n))) :
    ThreeLowPairRank.Q P (82+576*(17750879242396777035+2^64*n)) :=
  Row314Exact62Original.original grant n inv prior
#print axioms consume
end CollatzConjecture.Row314Exact62OriginalClient
