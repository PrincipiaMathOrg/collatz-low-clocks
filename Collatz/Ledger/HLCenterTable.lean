import Collatz.Ledger.HLCenterCode

/-!
# Short returns with long opposite transitions

The input and output have the same shortcut length and odd count.
We fold the two parity words to check each numerator in the kernel.
-/

namespace CollatzConjecture.HLCenter

open HLScopeScore

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ab14_in : Valid 95 54 39671633420562565290297938585 :=
  check_code (w:=[true,true,true,true,true,true,true,true,true,true,true,true,true,
    true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false,true,false]) (by decide +kernel)

theorem ab14_out : Valid 95 54 39671918092299289108285814000 :=
  check_code (w:=[false,false,false,false,true,false,true,true,false,false,false,false,false,
    true,true,true,false,false,true,true,true,true,true,true,true,true,
    true,false,true,true,true,true,true,false,true,false,true,true,false,
    true,true,true,false,true,true,true,true,false,true,false,false,true,
    true,true,false,true,true,false,true,true,true,true,true,true,false,
    false,true,true,true,true,false,false,false,true,false,true,false,true,
    false,false,false,true,false,false,true,true,true,false,false,false,false,
    true,false,false,false]) (by decide +kernel)

theorem ab15_in : Valid 80 47 1235332474676941786616299 :=
  check_code (w:=[true,true,true,true,true,true,true,true,true,true,true,true,true,
    true,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true,false,true,false,true,false,true,false,true,false,true,false,
    true,false]) (by decide +kernel)

theorem ab15_out : Valid 80 47 1235376207806418878915740 :=
  check_code (w:=[false,false,true,true,false,true,false,false,false,false,true,true,true,
    true,true,true,true,true,true,true,true,true,true,false,true,true,
    true,false,true,true,true,true,false,true,false,false,true,true,true,
    false,true,true,false,true,true,true,true,true,true,false,false,true,
    true,true,true,false,false,false,true,false,true,false,true,false,false,
    false,true,false,false,true,true,true,false,false,false,false,true,false,
    false,false]) (by decide +kernel)

theorem ba_in : Valid 15 8 58975 :=
  check_code (w:=[true,false,true,false,true,false,true,false,true,false,true,false,true,
    false,true]) (by decide +kernel)

theorem ba14_out : Valid 15 8 12145 :=
  check_code (w:=[true,true,true,true,false,true,false,true,true,false,false,false,true,
    false,false]) (by decide +kernel)

theorem ba15_out : Valid 15 8 35374 :=
  check_code (w:=[false,true,false,true,true,true,false,false,true,true,true,false,true,
    false,false]) (by decide +kernel)

#print axioms ab14_in
#print axioms ab14_out
#print axioms ab15_in
#print axioms ab15_out
#print axioms ba_in
#print axioms ba14_out
#print axioms ba15_out

end CollatzConjecture.HLCenter
