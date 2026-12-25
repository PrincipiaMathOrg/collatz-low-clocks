import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletWholeCalledFoot
open WalletWholeCalledExit (B O)
open ThreeHeightSixGateCertificates (Gate value)
open Row314FootRank (Foot b2187_1311)
open Row314JointCheap (book729_13)
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem genuine (k : ℕ) : Row314FootCallerCheap.Called (O (150729+262144*k)) :=by
  let v:=150729+262144*k
  let t:=230+243*v
  let g:=book729_13[0]'(by decide +kernel)
  refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),t,?_,?_⟩
  · let f:=b2187_1311[0]'(by decide +kernel)
    refine ⟨b2187_1311,.of2187_1311,f,List.getElem_mem (by decide +kernel),?_⟩
    change (427474+419904*t)%150994944=241523218%150994944
    dsimp [t,v];omega
  · change 139530216754+146767085568*(150729+262144*k)=614868274+603979776*t
    dsimp [t,v];omega

theorem paid_caller (k : ℕ) (below : ∀ n,0<n → n≤2*B (150729+262144*k) → ReachesOne n) :
    Row314FootCallerCheap.Called (O (150729+262144*k)) ∧
    ReachesOne (9*B (150729+262144*k)-1) ∧ ReachesOne (9*O (150729+262144*k)-1) :=
  ⟨genuine k,WalletWholeCalledExit.discharges k below⟩
#print axioms genuine
#print axioms paid_caller
end CollatzConjecture.WalletWholeCalledFoot
