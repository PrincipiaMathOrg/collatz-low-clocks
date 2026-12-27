import Collatz.Community.Ledger.FifthUniversalPrice
import Collatz.Community.Ledger.Row314BuyerFootprints
namespace CollatzConjecture.FifthBuyerRank

open FifthCarryAxis (b d)
open Row314BuyerFootprints (weight Kept)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (Tight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Guard (L h : ℕ) : Prop := Tight Shield (Kept L) h ∧ h%32768≠20871 ∧
    ¬Row314CompSixCuts.Six h ∧ ¬Row314CommonRank.Paid (weight L) h ∧ ¬Checked h

theorem buyer_prior {L : ℕ} {P : ℕ→Prop} : Row314BuyerFootprints.Remaining L P ↔
    FifthRankReplacement.Prior (weight L) (Guard L) P := by
  constructor
  · intro old h g
    exact old h g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  · intro newer h a b c d e
    exact newer h ⟨a,b,c,d,e⟩

theorem prices (L t : ℕ) : weight L (b t)=2^30*b t ∧ weight L (d t)=2^30*d t ∧
    11352*weight L (d t)<weight L (b t) ∧ weight L (b t)<11353*weight L (d t) :=
  FifthUniversalPrice.prices (Row314BuyerFootprints.Allowed L) L t

theorem all_buyers {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L r x : ℕ)
    (fresh : TriplingAgreementBelowWith (FifthRankReplacement.weight (weight L) r) P x) :
    TriplingAgreementBelowWith (weight L) P x :=
  FifthUniversalPrice.replay inv (Row314BuyerFootprints.Allowed L) L r x fresh

theorem base_interval (L r : ℕ) {x : ℕ} (small : x<b 0) :
    FifthRankReplacement.weight (weight L) r x=weight L x := FifthRankReplacement.base_interval _ _ small

theorem side_rows (L r x : ℕ) (side : x%288=244 ∨ x%144=91) :
    FifthRankReplacement.weight (weight L) r x=weight L x := FifthRankReplacement.other_rows _ _ (by omega)

theorem successor {L : ℕ} (big : 2^77<L) (r : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FifthRankReplacement.Remaining (weight L) (Guard L) ReachesOne r :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (buyer_prior.trans
    (FifthUniversalPrice.transfer invariant (Row314BuyerFootprints.Allowed L) L (Guard L) r))

#print axioms buyer_prior
#print axioms prices
#print axioms all_buyers
#print axioms base_interval
#print axioms side_rows
#print axioms successor
end CollatzConjecture.FifthBuyerRank
