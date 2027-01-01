import Collatz.Community.Ledger.WalletHardDonorWords
import Collatz.Community.Ledger.Lower16SiblingWallet
import Collatz.Community.Ledger.NativeLowerDepthSource
namespace CollatzConjecture.WalletHardDonorSupport
open Lower16DutyEndpoints (b z)
open WalletHardDonorBase (donor)
open WalletHardSharpSpine (Head)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent Below)
open HeavyLockOriginalPrice (Mark cost)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
def Hit (t : ℕ) : Prop :=
  (∃ k w, Head (28+2*k) t w ∧ (3^(k+7)*w)%512=237) ∨
  (∃ k w, Head (29+2*k) t w ∧ (3^(k+8)*w)%2048=1833)
theorem meet {t : ℕ} (hit : Hit t) : Meets (b t) (9*donor t-1) :=by
  rcases hit with ⟨k,w,head,r⟩|⟨k,w,head,r⟩
  · exact ⟨_,_,WalletHardDonorWords.even_contact head r⟩
  · exact ⟨_,_,WalletHardDonorWords.odd_contact head r⟩
theorem pay {t : ℕ} {extra : ℕ→Prop} (mark : Mark extra (b t)) (hit : Hit t)
    {P : ℕ→Prop} (inv : ∀ x,P x↔P (shortcutStep x)) (below : Below (cost extra) P (b t)) : Q P (b t) :=by
  classical
  have md : Mark extra (donor t) :=(Lower16SiblingWallet.siblings mark).1
  have small : donor t<b t :=by dsimp [donor,b,Lower16SiblingPaths.D,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
  have pos : 0<donor t :=by dsimp [donor,Lower16SiblingPaths.D,NativeUpperPathAPI.value];omega
  have one : donor t%9=1 :=by dsimp [donor,Lower16SiblingPaths.D,NativeUpperPathAPI.value];omega
  have fee : cost extra (donor t)<cost extra (b t) :=by
    simpa only [show cost extra (donor t)=donor t from Row314CostlyTerminalLift.at_discount md,
      show cost extra (b t)=b t from Row314CostlyTerminalLift.at_discount mark] using small
  have bought : Q P (donor t) :=below _ pos one fee
  have opp : Meets (9*b t-1) (donor t) :=⟨12,31,WalletHardDonorBase.opposite t⟩
  exact (meet_labels inv (meet hit)).trans (bought.symm.trans (meet_labels inv opp).symm)
theorem marked {e t : ℕ} (cb : Callback e) (eq : parent e=b t) : Mark Extra (b t) :=by
  have deep : 65536 ∣ NativeLowerDepthSource.E (parent e) :=by
    rw [eq];dsimp [NativeLowerDepthSource.E,b,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
  rcases NativeLowerDepthSource.split cb deep with ⟨covered,_⟩|⟨mark,_⟩
  · have addr:=NativeLowerDepthSource.address covered
    rw [eq] at addr
    have fixed : b t%191102976=113168530 :=by dsimp [b,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
    rw [fixed] at addr
    exact False.elim ((by decide +kernel : (191102976,113168530)∉NativeLowerDepthTerminals.charts) addr)
  · exact eq ▸ mark
#print axioms marked
#print axioms pay
end CollatzConjecture.WalletHardDonorSupport
