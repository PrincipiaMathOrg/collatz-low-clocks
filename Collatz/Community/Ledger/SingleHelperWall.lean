import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314FundedBasin

/-!
# Single-helper wall dichotomy: `PaidCrossed` / `NewPurchase`

Part `lean-355019b7aba8`, clause 3 of note `n-baf70ea048`.

For an eligible helper `c` (`0 < c`, `c % 9 = 1`) meeting both arms of
`B = parent h = 82 + 288h` in either orientation (straight:
`Meets B c`, `Meets (9B-1) (9c-1)`; crossed: `Meets B (9c-1)`,
`Meets (9B-1) c`):

* if `old c < old B`, then `Row314PaidCrossed.PaidCrossed old h`,
  contradicting `Source.crossed`;
* if `¬ old c < old B`, the prepaid rank drops, and the `Q`-transfer
  holds, then `Row314PrepaidFrontier.NewPurchase B`, contradicting
  `Source.prepaid`.

Hence a `Source h` forces neither price for any such single helper.
A general book `Row314FundedBasin.Path` alone contradicts no landed
guard (the guards are single-helper); the conditional form below
spells out the extra conjuncts needed.
-/

namespace CollatzConjecture.SingleHelperWall

open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open ThreeLowPairRank (Q)

/-- The two meeting orientations of an eligible helper `c` against the
arms of `parent h`. -/
def MeetsBoth (h c : ℕ) : Prop :=
  (Row314SmallerTransfers.Meets (parent h) c ∧
    Row314SmallerTransfers.Meets (9 * parent h - 1) (9 * c - 1)) ∨
  (Row314SmallerTransfers.Meets (parent h) (9 * c - 1) ∧
    Row314SmallerTransfers.Meets (9 * parent h - 1) c)

/-- Old-price branch: a cheaper eligible helper meeting both arms, in
either orientation, is a `PaidCrossed` witness. -/
theorem paidCrossed_of_meets {h c : ℕ} (cp : 0 < c) (cu : c % 9 = 1)
    (lt : old c < old (parent h)) (meet : MeetsBoth h c) :
    Row314PaidCrossed.PaidCrossed old h := by
  rcases meet with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨c, cp, cu, lt, m1, m2⟩)))
  · exact Or.inr ⟨c, cp, cu, lt, m1, m2⟩

/-- Prepaid branch: an eligible helper that is not cheaper at the old
rank, is cheaper at the prepaid rank, and carries the `Q`-transfer is
a `NewPurchase` witness. -/
theorem newPurchase_of {h c : ℕ} (cp : 0 < c) (cu : c % 9 = 1)
    (notlt : ¬ old c < old (parent h))
    (ranklt : Row314PrepaidFrontier.rank c <
      Row314PrepaidFrontier.rank (parent h))
    (transfer : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P c → Q P (parent h)) :
    Row314PrepaidFrontier.NewPurchase (parent h) :=
  ⟨c, cp, cu, notlt, ranklt, transfer⟩

/-- The wall: no eligible single helper meeting both arms can also
drop the prepaid rank with a `Q`-transfer at a `Source`. -/
theorem wall {h c : ℕ} (src : Row314ResidualBuyerRank.Source h)
    (cp : 0 < c) (cu : c % 9 = 1) (meet : MeetsBoth h c)
    (ranklt : Row314PrepaidFrontier.rank c <
      Row314PrepaidFrontier.rank (parent h))
    (transfer : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P c → Q P (parent h)) : False := by
  by_cases lt : old c < old (parent h)
  · exact src.crossed (paidCrossed_of_meets cp cu lt meet)
  · exact src.prepaid (newPurchase_of cp cu lt ranklt transfer)

/-- Neither-price form: at a `Source`, an eligible helper meeting both
arms is not cheaper at the old rank, and does not simultaneously drop
the prepaid rank and carry the `Q`-transfer. -/
theorem source_forces_neither_price {h c : ℕ}
    (src : Row314ResidualBuyerRank.Source h)
    (cp : 0 < c) (cu : c % 9 = 1) (meet : MeetsBoth h c) :
    ¬ old c < old (parent h) ∧
    ¬ (Row314PrepaidFrontier.rank c <
        Row314PrepaidFrontier.rank (parent h) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Q P c → Q P (parent h)) := by
  constructor
  · intro lt
    exact src.crossed (paidCrossed_of_meets cp cu lt meet)
  · rintro ⟨ranklt, transfer⟩
    exact wall src cp cu meet ranklt transfer

/-- Conditional book form: a general
`Row314FundedBasin.Path old (old B) B (9B-1)` contradicts no landed
guard by itself; with the extra single-helper conjuncts spelled out
here (an eligible `c` meeting both arms, prepaid rank drop, and
`Q`-transfer) it is impossible at a `Source`. -/
theorem book_pays_at_rankR {h c : ℕ}
    (src : Row314ResidualBuyerRank.Source h)
    (_path : Row314FundedBasin.Path old (old (parent h)) (parent h)
      (9 * parent h - 1))
    (cp : 0 < c) (cu : c % 9 = 1) (meet : MeetsBoth h c)
    (ranklt : Row314PrepaidFrontier.rank c <
      Row314PrepaidFrontier.rank (parent h))
    (transfer : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P c → Q P (parent h)) : False :=
  wall src cp cu meet ranklt transfer

#print axioms paidCrossed_of_meets
#print axioms wall
#print axioms source_forces_neither_price
#print axioms book_pays_at_rankR

end CollatzConjecture.SingleHelperWall
