import Collatz.Community.Ledger.WalletNinefoldMiddleResidual
import Collatz.Community.Ledger.WalletSoleMiddlePrice
namespace CollatzConjecture.WalletSoleNativeExit
open WalletSoleSignedFloor (Y)
open WalletSoleLockPurchases (O)
open WalletNativeNinefold (sample)
open Row314CommonRank (Guard parent)
open OriginalMarkedOwner (Mark)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def Branch (c h : ℕ) (k : ℕ) :=ReachesOne (3*sample h) ∨
  ∃ u,parent h=O u ∧ c=WalletSoleSignedFloor.c u ∧ ¬2^k∣Y u+17

theorem ordinary {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (below : ∀ n,0<n → n<c → ReachesOne n) : ∃ h,Guard h ∧
    Row314CostedPointed.terminal h c ∧ ReachesOne (sample h) ∧ ¬ReachesOne (9*sample h) ∧ Branch c h 39 :=by
  obtain ⟨h,z,g,res,term,_,_,lo,hi,alt⟩:=WalletNinefoldMiddleResidual.witness mark below
  refine ⟨h,g,term,lo,hi,?_⟩
  rcases alt with live|⟨u,_,_,addr,gate⟩
  · exact .inl live
  · refine .inr ⟨u,addr,gate,fun locked=>?_⟩
    apply res.2.2.2.1
    exact WalletSoleMiddlePrice.ordinary.paid u h addr locked (fun n np small=>below n np (by rw [gate];exact small))

theorem native {c : ℕ} (mark : Mark Extra c)
    (below : ∀ n,0<n → n<c → ReachesOne n) : ∃ h,Guard h ∧
    Row314CostedPointed.terminal h c ∧ ReachesOne (sample h) ∧ ¬ReachesOne (9*sample h) ∧ Branch c h 31 :=by
  obtain ⟨h,z,g,res,term,_,_,lo,hi,alt⟩:=WalletNinefoldMiddleResidual.witness mark below
  refine ⟨h,g,term,lo,hi,?_⟩
  rcases alt with live|⟨u,_,_,addr,gate⟩
  · exact .inl live
  · refine .inr ⟨u,addr,gate,fun locked=>?_⟩
    rcases WalletSoleMiddlePrice.crossed.paid u h addr locked (fun n np small=>below n np (by rw [gate];exact small)) with paid|cross
    · exact res.2.2.2.1 paid
    · exact res.2.2.2.2 (.inr (.inr cross))
#print axioms ordinary
#print axioms native
end CollatzConjecture.WalletSoleNativeExit
