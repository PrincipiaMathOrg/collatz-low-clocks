import Collatz.Community.Ledger.Row314PaidCrossed

namespace CrossedSwappedTransfer

open CollatzConjecture.Row314CommonRank (parent Below)
open CollatzConjecture.ThreeLowPairRank (Q)

#check @CollatzConjecture.Row314PaidCrossed.pay_crossed
#check @CollatzConjecture.Row314PaidCrossed.Crossed
#check @CollatzConjecture.Row314CommonRank.Below

theorem crossed_swapped_transfer {W h : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (CollatzConjecture.shortcutStep n))
    (fund : CollatzConjecture.Row314PaidCrossed.Crossed W h)
    (below : Below W P (parent h)) :
    Q P (parent h) :=
  CollatzConjecture.Row314PaidCrossed.pay_crossed inv fund below

end CrossedSwappedTransfer
