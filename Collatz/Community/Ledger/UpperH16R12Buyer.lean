import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314DirectSupport

namespace CollatzConjecture.UpperH16R12
open NativeUpperPathAPI (Form Tree value upper verify)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
open NativeProfileFlow (ordinary admitFloor)
/-- Tag-R readiness via a DirectSupport gate donor family (mirror of UpperH16Gate28R0). -/
theorem readyDirect {A S a s : ℕ} (ok : ordinary A S a s)
    (hd : ∀ z, Row314DirectSupport.Donors (a + s * z)) : NativeProfileFlow.Ready A S a s :=
  admitFloor ok (fun z => Or.inl (Or.inr (Or.inr (Or.inl (hd z)))))
def buyer : Form := ⟨61761185959157074,77998046721343488,26⟩
end CollatzConjecture.UpperH16R12
