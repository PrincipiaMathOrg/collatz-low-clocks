import Collatz.Community.Ledger.WalletHardDonorSupport
import Collatz.Community.Ledger.WalletHardChainLinks
namespace CollatzConjecture.WalletHardChainSupport
open Lower16DutyEndpoints (b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardChainLinks (New)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (Below)
open HeavyLockOriginalPrice (Mark cost)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
theorem pay {t : ℕ} {extra : ℕ→Prop} (mark : Mark extra (b t)) (hit : New t)
    {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) (below : Below (cost extra) P (b t)) : Q P (b t) :=by
  classical
  obtain ⟨md,mf⟩:=Lower16SiblingWallet.siblings mark
  have ask {c : ℕ} (mc : Mark extra c) (pos : 0<c) (one : c%9=1) (small : c<b t) : Q P c :=by
    apply below c pos one
    simpa only [show cost extra c=c from Row314CostlyTerminalLift.at_discount mc,
      show cost extra (b t)=b t from Row314CostlyTerminalLift.at_discount mark] using small
  have d : Q P (donor t) :=ask md (by dsimp [donor,Lower16SiblingPaths.D,NativeUpperPathAPI.value];omega)
    (by dsimp [donor,Lower16SiblingPaths.D,NativeUpperPathAPI.value];omega)
    (by dsimp [donor,b,Lower16SiblingPaths.D,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega)
  have f : Q P (other t) :=ask mf (by dsimp [other,Lower16SiblingPaths.F,NativeUpperPathAPI.value];omega)
    (by dsimp [other,Lower16SiblingPaths.F,NativeUpperPathAPI.value];omega)
    (by dsimp [other,b,Lower16SiblingPaths.F,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega)
  obtain ⟨start,middle⟩:=WalletHardChainLinks.links hit
  have endmeet : Meets (9*b t-1) (donor t) :=⟨12,31,WalletHardDonorBase.opposite t⟩
  exact (meet_labels inv start).trans (f.symm.trans ((meet_labels inv middle).trans (d.symm.trans (meet_labels inv endmeet).symm)))
#print axioms pay
end CollatzConjecture.WalletHardChainSupport
