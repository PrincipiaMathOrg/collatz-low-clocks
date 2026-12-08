import Collatz.Community.Ledger.S3Hensel185774861Part0
import Collatz.Community.Ledger.S3Hensel185774861Part1

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Hensel185774861

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

theorem suffix : RangeCond 185774861 191039410 174804 185774862 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r57 r56) r55) r54) r53) r52) r51) r50) r49) r48) r47) r46) r45) r44) r43) r42) r41) r40) r39) r38) r37) r36) r35) r34) r33) r32) r31) r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 185774861 191039410 := by

  apply allPairs_of_suffix (N:=185774861) (K:=5264549) (M:=3290343) (σ:=1974206) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

open ThreeRiseArithmetic

theorem actual {a b e f x y z : ℕ} (r1 : Run a e x y) (r2 : Run b f y z)

    (hx : x+1≤2^185774861) : a+b≤191039410 := S3AnchorActualClient.universal allPairs r1 r2 hx

end CollatzConjecture.S3Hensel185774861

#print axioms CollatzConjecture.S3Hensel185774861.allPairs

#print axioms CollatzConjecture.S3Hensel185774861.actual
