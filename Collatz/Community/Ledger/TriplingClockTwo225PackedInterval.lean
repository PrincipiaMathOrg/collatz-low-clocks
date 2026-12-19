import Collatz.Community.Ledger.TriplingClockTwo225NumericalInterval
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingClockTwo225Retained
namespace CollatzConjecture.TriplingClockTwo225PackedInterval
/-- The already-proved checker equivalence discharges the ACTUAL canonical certificate. -/
theorem certified : TriplingClockTwo225Retained.Certified := by
  refine ⟨TriplingGatesKernelBridge.toCanonical t1, ?_⟩
  exact TriplingGatesKernelBridge.canonical_accepts numerical_checked

theorem profile_225_closed {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B u v : Nat}
    (base : B=4*u) (admit : B%9=1) (oddU : Odd u) (oddV : Odd v)
    (shape : 3^5*u=1+2^2*v)
    (below : TriplingAgreementBelowWith TriplingClockTwo225Retained.rank P B) :
    P u ↔ P v :=
  TriplingClockTwo225Retained.physical_of_index certified hp base admit oddU oddV shape below

theorem collatz (low : TriplingClockTwo225Retained.Remaining ReachesOne)
    (n : Nat) (pos : 0<n) : ReachesOne n :=
  TriplingClockTwo225Retained.collatz certified low n pos
#print axioms certified
#print axioms profile_225_closed
#print axioms collatz
end CollatzConjecture.TriplingClockTwo225PackedInterval
