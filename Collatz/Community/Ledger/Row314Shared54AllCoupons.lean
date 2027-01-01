import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314Shared54Trit00
import Collatz.Community.Ledger.Row314Shared54Trit01
import Collatz.Community.Ledger.Row314Shared54Trit02
import Collatz.Community.Ledger.Row314Shared54Trit03
import Collatz.Community.Ledger.Row314Shared54Trit04
import Collatz.Community.Ledger.Row314Shared54Trit05
import Collatz.Community.Ledger.Row314Shared54Trit06
import Collatz.Community.Ledger.Row314Shared54Trit07
import Collatz.Community.Ledger.Row314Shared54Trit08
import Collatz.Community.Ledger.Row314Shared54Trit09
import Collatz.Community.Ledger.Row314Shared54Trit10
import Collatz.Community.Ledger.Row314Shared54Trit11
import Collatz.Community.Ledger.Row314Shared54Trit12
import Collatz.Community.Ledger.Row314Shared54Trit13
import Collatz.Community.Ledger.Row314Shared54Trit14
import Collatz.Community.Ledger.Row314Shared54Trit15
import Collatz.Community.Ledger.Row314Shared54Trit16
import Collatz.Community.Ledger.Row314Shared54Trit17
import Collatz.Community.Ledger.Row314Shared54Trit18
import Collatz.Community.Ledger.Row314Shared54Trit19
import Collatz.Community.Ledger.Row314Shared54Trit20
import Collatz.Community.Ledger.Row314Shared54Trit21
import Collatz.Community.Ledger.Row314Shared54Trit22
import Collatz.Community.Ledger.Row314Shared54Trit23
import Collatz.Community.Ledger.Row314Shared54Trit24
import Collatz.Community.Ledger.Row314Shared54Trit25
import Collatz.Community.Ledger.Row314Shared54Trit26

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_0_9 : Span 0 9 := trits (r:=0) (m:=9) part_0_27 part_9_27 part_18_27

theorem part_3_9 : Span 3 9 := trits (r:=3) (m:=9) part_3_27 part_12_27 part_21_27

theorem part_6_9 : Span 6 9 := trits (r:=6) (m:=9) part_6_27 part_15_27 part_24_27

theorem part_0_3 : Span 0 3 := trits (r:=0) (m:=3) part_0_9 part_3_9 part_6_9

theorem part_1_9 : Span 1 9 := trits (r:=1) (m:=9) part_1_27 part_10_27 part_19_27

theorem part_4_9 : Span 4 9 := trits (r:=4) (m:=9) part_4_27 part_13_27 part_22_27

theorem part_7_9 : Span 7 9 := trits (r:=7) (m:=9) part_7_27 part_16_27 part_25_27

theorem part_1_3 : Span 1 3 := trits (r:=1) (m:=3) part_1_9 part_4_9 part_7_9

theorem part_2_9 : Span 2 9 := trits (r:=2) (m:=9) part_2_27 part_11_27 part_20_27

theorem part_5_9 : Span 5 9 := trits (r:=5) (m:=9) part_5_27 part_14_27 part_23_27

theorem part_8_9 : Span 8 9 := trits (r:=8) (m:=9) part_8_27 part_17_27 part_26_27

theorem part_2_3 : Span 2 3 := trits (r:=2) (m:=3) part_2_9 part_5_9 part_8_9

theorem part_0_1 : Span 0 1 := trits (r:=0) (m:=1) part_0_3 part_1_3 part_2_3

theorem all_bought (t : ℕ) : Bought (val source t) := by simpa using part_0_1 t

theorem original_issuer {h t : ℕ} (addr : Row314CommonRank.parent h = val source t) :

    Row314CommonRank.Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by

  apply funded addr _ (all_bought t)

  have eqn : val source t = Row314Source4575Paid.source (1162653 + 4194304*t) := by

    unfold val source Row314Source4575Paid.source
    omega

  rw [eqn]
  exact Row314Source4575Paid.source_stock _


#print axioms original_issuer

end CollatzConjecture.Row314Shared54Coupons
