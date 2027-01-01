import Collatz.Community.Ledger.FirstPriceCertificate

/-! Exact first drops for infinite progressions from the long runs,
the low interval and the paired-weight filter. Locations of maxima
within each finite family are checked separately. -/
namespace CollatzConjecture.InitialRunRecords35
open FirstPriceCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

theorem first791 (t : ℕ) : First (1090012421463243489279 + 2^791*t) 791 :=
  family 1090012421463243489279 791 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem first777 (t : ℕ) : First (1635018632194865233919 + 2^777*t) 777 :=
  family 1635018632194865233919 777 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem first753 (t : ℕ) : First (2409316649134628798463 + 2^753*t) 753 :=
  family 2409316649134628798463 753 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem first547 (t : ℕ) : First (12235060455 + 2^547*t) 547 :=
  family 12235060455 547 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem paired102 (t : ℕ) : First (2103994920955545380699 + 2^102*t) 102 :=
  family 2103994920955545380699 102 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem paired108 (t : ℕ) : First (2103994920955545380711 + 2^108*t) 108 :=
  family 2103994920955545380711 108 (by decide) (by decide) (by decide) (by decide +kernel) t

#print axioms first791
#print axioms first777
#print axioms first753
#print axioms first547
#print axioms paired102
#print axioms paired108
end CollatzConjecture.InitialRunRecords35
