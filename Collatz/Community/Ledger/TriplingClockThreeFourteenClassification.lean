import Collatz.Community.Ledger.TriplingClockThreeFifthsClassification
import Collatz.Community.Ledger.TriplingClockThreeSixteenClassification

namespace CollatzConjecture.TriplingClockThreeFourteenClassification
open TriplingLowClockFreeProfiles
open TriplingClockThreeSixthClassification (baseBanned)
open TriplingClockThreeSixteenClassification (deepThree)

/-- Sven's wider dyadic exclusion includes the depth-six class in the 29-class certificate. -/
theorem off_previous_six {n : ℕ} (off : ∀ t ∈ deepThree, n % t.1 ≠ t.2) :
    n % 9216 ≠ 4672 := by
  have h : n % 1024 ≠ 576 := off (1024,576) (by decide)
  omega

/-- Eight clock-two and six clock-three profiles remain on the jointly free physical domain. -/
theorem of_free {d D g u v : ℕ}
    (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (offThree : ∀ t ∈ deepThree, (2^d*u)%t.1 ≠ t.2)
    (off3520 : (2^d*u)%4608≠3520) (off2368 : (2^d*u)%4608≠2368)
    (off1504 : (2^d*u)%2304≠1504) (off928 : (2^d*u)%2304≠928)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 ∧ (g=2 → d≤4) ∧ (g=3 → d≤2 ∨ (d=3 ∧ D=5)) := by
  obtain ⟨profile,clock,_,two⟩ := TriplingClockThreeFifthsClassification.of_free
    free off3520 off2368 (off_previous_six offThree) off1504 off928 ou ov hg adm phase shape
  exact ⟨profile,clock,two,TriplingClockThreeSixteenClassification.short_three
    offThree profile ov phase shape⟩

#print axioms off_previous_six
#print axioms of_free
end CollatzConjecture.TriplingClockThreeFourteenClassification
