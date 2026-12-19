import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet0
import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet1
import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet2
import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet3
namespace CollatzConjecture.OriginalSmallOwnerClocks
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
open OriginalSmallOwnerClockAPI (page left of_pages)
theorem paid {t : ℕ} (small : t<634) : ReachesOne (left t) ∧ ReachesOne (9*left t-1) :=by
  apply of_pages _ small
  intro j hj
  interval_cases j
  · exact OriginalSmallOwnerClockSheet0.p0
  · exact OriginalSmallOwnerClockSheet0.p1
  · exact OriginalSmallOwnerClockSheet0.p2
  · exact OriginalSmallOwnerClockSheet0.p3
  · exact OriginalSmallOwnerClockSheet0.p4
  · exact OriginalSmallOwnerClockSheet1.p5
  · exact OriginalSmallOwnerClockSheet1.p6
  · exact OriginalSmallOwnerClockSheet1.p7
  · exact OriginalSmallOwnerClockSheet1.p8
  · exact OriginalSmallOwnerClockSheet1.p9
  · exact OriginalSmallOwnerClockSheet2.p10
  · exact OriginalSmallOwnerClockSheet2.p11
  · exact OriginalSmallOwnerClockSheet2.p12
  · exact OriginalSmallOwnerClockSheet2.p13
  · exact OriginalSmallOwnerClockSheet2.p14
  · exact OriginalSmallOwnerClockSheet3.p15
  · exact OriginalSmallOwnerClockSheet3.p16
  · exact OriginalSmallOwnerClockSheet3.p17
  · exact OriginalSmallOwnerClockSheet3.p18
  · exact OriginalSmallOwnerClockSheet3.p19
#print axioms paid
end CollatzConjecture.OriginalSmallOwnerClocks
