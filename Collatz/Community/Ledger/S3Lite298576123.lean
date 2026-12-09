import Collatz.Community.Ledger.S3Lite298576123Part0a
import Collatz.Community.Ledger.S3Lite298576123Part0b
import Collatz.Community.Ledger.S3Lite298576123Part1a
import Collatz.Community.Ledger.S3Lite298576123Part1b
import Collatz.Community.Ledger.S3Lite298576123Part2a
import Collatz.Community.Ledger.S3Lite298576123Part2b
import Collatz.Community.Ledger.S3Lite298576123Part3
set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Lite298576123

open Collatz.TwoRise CollatzConjecture.RiseLite.Kernel RiseLite.Assembly RiseLite.Blocks RiseLite.Eval

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

theorem suffix : RangeCond 298576123 312625532 2776090 298576124 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r33 r32) r31) r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 298576123 312625532 := by

  apply allPairs_of_suffix (N:=298576123) (K:=14049409) (M:=8780880) (σ:=5268528) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

end CollatzConjecture.S3Lite298576123

#print axioms CollatzConjecture.S3Lite298576123.allPairs
