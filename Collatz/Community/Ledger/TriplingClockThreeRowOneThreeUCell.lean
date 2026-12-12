import Collatz.Community.Ledger.TriplingClockThreeDepthSixTreeA

/-! # Row (3;1,3), u side: one cell at u = 86093339 mod 144*3^13

The mixed-germ candidate of note n-7f4029fbfc on the u side of the clock-three profile
(g;d,D) = (3;1,3) sits at the 2-adic point u2 = -13/9 and the 3-adic point u3 = -103.
Those two coordinates pin the single affine cell

  a + s*k,   a = 86093339,  s = 229582512 = 144*3^13,

since a % 16 = 11 = (-13/9) % 16 and a % 3^13 = 1594220 = (-103) % 3^13.

`certificate` is the kernel evaluation of `TriplingChargedClassRank.gSafe` on that cell at the
29-class DepthSix list and the original strict budget (F, den) = (38, 38), with the single-word
cover of the 28-letter word

  ODDDDDDIIIDIIDIIDIIIRHHHOHHI      (D=0, H=1, O=2, I=3, G=4, R=5)

which buys one gate, the `R` at position 21. The one gate form is (127401832, 339738624); it
avoids all 29 charged classes and its size is 1*127401832 < 38*86093339, so `pay` grants it.
The walk ends at the form (3981307, 10616832) with 38*3981307 < 38*86093339.

`descent` and `descent_rank` are the usable content: every member of the cell shares its label
with a positive value that is strictly cheaper at the original 38-budget, so no limit point of
the candidate germ can sit on this cell. The certificate covers one cell of the (3;1,3) u side.
It does not close the row.

`coarse_twelve_rejected` records that depth 13 is the first ternary depth at which this word is
accepted: the depth-twelve coarsening 9565835 mod 144*3^12 of the same 3-adic point is rejected.
-/

namespace CollatzConjecture.TriplingClockThreeRowOneThreeUCell

open TriplingChargedClassRank (gSafe gSafe_sound Prices prices)
open TriplingLowClockTree (NCover)

/-- The 28-letter word `ODDDDDDIIIDIIDIIDIIIRHHHOHHI` under `D=0, H=1, O=2, I=3, G=4, R=5`. -/
def w876cWord : List ℕ :=
  [2,0,0,0,0,0,0,3,3,3,0,3,3,0,3,3,0,3,3,3,5,1,1,1,2,1,1,3]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The digit list is the ledger encoding of the printed word. -/
theorem w876cWord_eq :
    w876cWord = TriplingTowerForkRoute.digits "ODDDDDDIIIDIIDIIDIIIRHHHOHHI" := by decide

/-- The cell `86093339 mod 144*3^13` is covered by the one-gate word at the 29-class
DepthSix list and the original strict budget. -/
theorem certificate :
    gSafe TriplingClockThreeDepthSixTree.banned 38 38 (.word w876cWord) 86093339 229582512 = true := by
  decide +kernel

/-- Depth 13 is the first ternary depth that works for this word: at depth 12 the same
3-adic point, `9565835 mod 144*3^12`, is rejected. -/
theorem coarse_twelve_rejected :
    gSafe TriplingClockThreeDepthSixTree.banned 38 38 (.word w876cWord) 9565835 76527504 = false := by
  decide +kernel

/-- Every member of the cell has the label of a positive value that is strictly cheaper at the
original 38-budget, for any price function paying the permitted forms. -/
theorem descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices TriplingClockThreeDepthSixTree.banned V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (k : ℕ)
    (budget : 38*(86093339+229582512*k) ≤ V B) :
    ∃ y, 0<y ∧ 38*y < 38*(86093339+229582512*k) ∧
      (P (86093339+229582512*k) ↔ P y) :=
  gSafe_sound hp price below (.word w876cWord) 86093339 229582512 k certificate budget

/-- The same at the one rank `TriplingChargedClassRank.rank banned`, with no price premise. -/
theorem descent_rank {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith TriplingClockThreeDepthSixTree.rank P B) (k : ℕ)
    (budget : 38*(86093339+229582512*k) ≤ TriplingClockThreeDepthSixTree.rank B) :
    ∃ y, 0<y ∧ 38*y < 38*(86093339+229582512*k) ∧
      (P (86093339+229582512*k) ↔ P y) :=
  descent hp (prices _) below k budget

#print axioms w876cWord_eq
#print axioms certificate
#print axioms coarse_twelve_rejected
#print axioms descent
#print axioms descent_rank

end CollatzConjecture.TriplingClockThreeRowOneThreeUCell
