import Collatz.Community.Ledger.FirstPriceCertificate

/-! A late descent from the O^37 family. Both statements range over
unbounded binary lifts. The extremal rank in the finite family is a
separate numerical calculation. -/
namespace CollatzConjecture.LongInitialRunRecord
open FirstPriceCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

theorem first783 (t : ℕ) : First (2153226217049406046207 + 2^783*t) 783 :=
  family 2153226217049406046207 783 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem first654 (t : ℕ) : First (3451714582702194687 + 2^654*t) 654 :=
  family 3451714582702194687 654 (by decide) (by decide) (by decide) (by decide +kernel) t

#print axioms first783
#print axioms first654
end CollatzConjecture.LongInitialRunRecord
