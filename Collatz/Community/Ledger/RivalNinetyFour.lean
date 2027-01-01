import Collatz.Community.Ledger.RivalResidues

/-! At every multiple of nine from 2^20, the clock-94 endpoint
is decided by the smaller first arrivals alone. -/
namespace CollatzConjecture.RivalResidues
open CommonContinuation ExactArrival TwoNeighborWinners OptimalEndpoint
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

theorem checked94 : checked (fun _ => false) 12 94 = true := by decide +kernel

theorem endpoint94 {n : ℕ} (hn : 2^20≤n) (hr : n%9=0) :
    Wins n 94 ↔ SmallerTest n 94 := by
  apply combine (exc:=fun _ => false) hn (by decide) (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  have : d=12 := by omega
  subst d
  exact checked94

#print axioms endpoint94
end CollatzConjecture.RivalResidues
