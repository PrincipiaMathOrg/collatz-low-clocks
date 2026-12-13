import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.OriginalAllH2Owners
import Collatz.Community.Ledger.WalletMarkPortfolio
namespace CollatzConjecture.WalletCurrentMarkBasin
open OriginalMarkedOwner (Mark)
open Row314CommonRank (parent)
open WalletConvergentOwners (Basin)
open OriginalPaidRayResidual (Merged)
open WalletOwnerSearchWindow (Eligible)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314PrepaidFrontier (old)

theorem exclude {extra : ℕ → Prop} {c : ℕ}
    (known : ∀ h,Eligible c h → ¬Merged (parent h) → Basin (parent h)) : ¬Mark extra c :=by
  intro marked
  obtain ⟨h,g,res,branch,site,_,bad⟩:=OriginalAllH2Owners.owner marked
  have eligible : Eligible c h :=⟨marked.1,g,branch,res.2.1,res.2.2.1,site⟩
  have basin:=known h eligible (fun same=>res.2.2.2.1 (Or.inl same))
  rcases bad with bad|bad
  · exact bad ((reachesOne_iff_shortcut _).mpr basin.1)
  · exact bad ((reachesOne_iff_shortcut _).mpr basin.2)

theorem price {c : ℕ} (known : ∀ h,Eligible c h → ¬Merged (parent h) → Basin (parent h)) :
    old c=Row314CostedPointed.K*OriginalMarkedOwner.tariff c :=by
  classical
  exact Row314CostlyTerminalLift.at_retained (exclude (extra:=Extra) known)
#print axioms exclude
#print axioms price
end CollatzConjecture.WalletCurrentMarkBasin
