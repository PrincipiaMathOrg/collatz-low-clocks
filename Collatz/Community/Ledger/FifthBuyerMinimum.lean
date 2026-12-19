import Collatz.Community.Ledger.FifthBuyerRank
import Collatz.Community.Ledger.FifthMinimumWallet
namespace CollatzConjecture.FifthBuyerMinimum
open Row314BuyerFootprints (Allowed weight)
open FifthCarryAxis (b d)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

noncomputable abbrev rank (L : ℕ) := FifthMinimumWallet.minimum (Allowed L) L

theorem comparison (L t : ℕ) :
    rank L (b t)=weight L (d t)+1 ∧ rank L (d t)=weight L (d t) ∧
    11352*rank L (b t)<weight L (b t) ∧ weight L (b t)<11353*rank L (b t) :=
  ⟨FifthMinimumWallet.caller _ _ _,FifthMinimumWallet.donor _ _ _,FifthMinimumWallet.ratio _ _ _⟩

theorem prior {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L : ℕ) :
    Row314BuyerFootprints.Remaining L P ↔
    FifthRankReplacement.Prior (rank L) (FifthBuyerRank.Guard L) P := by
  apply FifthBuyerRank.buyer_prior.trans
  constructor
  · intro old h guard
    exact (FifthMinimumWallet.callback inv (Allowed L) L (82+288*h)).mp (old h guard)
  · intro fresh h guard
    exact (FifthMinimumWallet.callback inv (Allowed L) L (82+288*h)).mpr (fresh h guard)

theorem criterion {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    FifthRankReplacement.Prior (rank L) (FifthBuyerRank.Guard L) ReachesOne :=
  (Row314BuyerFootprints.open_steps_iff_remaining big).trans (prior invariant L)

theorem base_interval (L : ℕ) {x : ℕ} (small : x<b 0) : rank L x=weight L x :=
  FifthMinimumWallet.base_interval _ _ small

theorem side_rows (L x : ℕ) (side : x%288=244 ∨ x%144=91) : rank L x=weight L x :=
  FifthMinimumWallet.other_rows _ _ (by omega)

#print axioms comparison
#print axioms prior
#print axioms criterion
end CollatzConjecture.FifthBuyerMinimum
