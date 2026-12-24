import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62TritBlock00
import Collatz.Community.Ledger.Row314Exact62TritBlock01
import Collatz.Community.Ledger.Row314Exact62TritBlock02
import Collatz.Community.Ledger.Row314Exact62TritBlock03
import Collatz.Community.Ledger.Row314Exact62TritBlock04
import Collatz.Community.Ledger.Row314Exact62TritBlock05
import Collatz.Community.Ledger.Row314Exact62TritBlock06
import Collatz.Community.Ledger.Row314Exact62TritBlock07
import Collatz.Community.Ledger.Row314Exact62TritBlock08
import Collatz.Community.Ledger.Row314Exact62TritBlock09
import Collatz.Community.Ledger.Row314Exact62TritBlock10
import Collatz.Community.Ledger.Row314Exact62TritBlock11
import Collatz.Community.Ledger.Row314Exact62TritBlock12
import Collatz.Community.Ledger.Row314Exact62TritBlock13
import Collatz.Community.Ledger.Row314Exact62TritBlock14
import Collatz.Community.Ledger.Row314Exact62TritBlock15
import Collatz.Community.Ledger.Row314Exact62TritBlock16
import Collatz.Community.Ledger.Row314Exact62TritBlock17
import Collatz.Community.Ledger.Row314Exact62TritBlock18
import Collatz.Community.Ledger.Row314Exact62TritBlock19
import Collatz.Community.Ledger.Row314Exact62TritBlock20
import Collatz.Community.Ledger.Row314Exact62TritBlock21
import Collatz.Community.Ledger.Row314Exact62TritBlock22
import Collatz.Community.Ledger.Row314Exact62TritBlock23
import Collatz.Community.Ledger.Row314Exact62TritBlock24
import Collatz.Community.Ledger.Row314Exact62TritBlock25
import Collatz.Community.Ledger.Row314Exact62TritBlock26
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_0_9 : ∀ k, Options (0+9*k) :=
  split (r:=0) (m:=9) cell_0_27 cell_9_27 cell_18_27

theorem cell_3_9 : ∀ k, Options (3+9*k) :=
  split (r:=3) (m:=9) cell_3_27 cell_12_27 cell_21_27

theorem cell_6_9 : ∀ k, Options (6+9*k) :=
  split (r:=6) (m:=9) cell_6_27 cell_15_27 cell_24_27

theorem cell_0_3 : ∀ k, Options (0+3*k) :=
  split (r:=0) (m:=3) cell_0_9 cell_3_9 cell_6_9

theorem cell_1_9 : ∀ k, Options (1+9*k) :=
  split (r:=1) (m:=9) cell_1_27 cell_10_27 cell_19_27

theorem cell_4_9 : ∀ k, Options (4+9*k) :=
  split (r:=4) (m:=9) cell_4_27 cell_13_27 cell_22_27

theorem cell_7_9 : ∀ k, Options (7+9*k) :=
  split (r:=7) (m:=9) cell_7_27 cell_16_27 cell_25_27

theorem cell_1_3 : ∀ k, Options (1+3*k) :=
  split (r:=1) (m:=3) cell_1_9 cell_4_9 cell_7_9

theorem cell_2_9 : ∀ k, Options (2+9*k) :=
  split (r:=2) (m:=9) cell_2_27 cell_11_27 cell_20_27

theorem cell_5_9 : ∀ k, Options (5+9*k) :=
  split (r:=5) (m:=9) cell_5_27 cell_14_27 cell_23_27

theorem cell_8_9 : ∀ k, Options (8+9*k) :=
  split (r:=8) (m:=9) cell_8_27 cell_17_27 cell_26_27

theorem cell_2_3 : ∀ k, Options (2+3*k) :=
  split (r:=2) (m:=3) cell_2_9 cell_5_9 cell_8_9

theorem cell_0_1 : ∀ k, Options (0+1*k) :=
  split (r:=0) (m:=1) cell_0_3 cell_1_3 cell_2_3

theorem total (t : ℕ) : Options t := by simpa using cell_0_1 t

#print axioms total

end CollatzConjecture.Row314Exact62Coupons
