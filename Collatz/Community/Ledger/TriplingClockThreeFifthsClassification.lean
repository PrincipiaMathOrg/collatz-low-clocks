import Collatz.Community.Ledger.TriplingClockThreeDepthSixClassification
import Collatz.Community.Ledger.TriplingLowClockFifthClassification

namespace CollatzConjecture.TriplingClockThreeFifthsClassification
open TriplingLowClockFreeProfiles
open TriplingClockThreeSixthClassification (baseBanned)

/-- After both fifth-depth clock-two charges, the free admitted coordinates consist of
eight clock-two profiles (both phases at depths 1–4) and eleven clock-three profiles. -/
theorem of_free {d D g u v : ℕ}
    (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (off3520 : (2^d*u)%4608≠3520) (off2368 : (2^d*u)%4608≠2368)
    (off4672 : (2^d*u)%9216≠4672)
    (off1504 : (2^d*u)%2304≠1504) (off928 : (2^d*u)%2304≠928)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 ∧ d≤5 ∧ (g=2 → d≤4) := by
  obtain ⟨profile,clock,depth⟩ := TriplingClockThreeDepthSixClassification.of_free
    free off3520 off2368 off4672 ou ov hg adm phase shape
  obtain ⟨_,two⟩ := TriplingLowClockFifthClassification.of_free
    (TriplingClockThreeSixthClassification.previous_free free)
    off3520 off2368 off1504 off928 ou ov hg adm phase shape
  exact ⟨profile,clock,depth,two⟩

#print axioms of_free
end CollatzConjecture.TriplingClockThreeFifthsClassification
