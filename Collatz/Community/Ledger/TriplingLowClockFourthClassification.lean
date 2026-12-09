import Collatz.Community.Ledger.TriplingLowClockFifthClassification

namespace CollatzConjecture.TriplingLowClockFourthClassification

open TriplingLowClockRank TriplingLowClockFreeProfiles
open TriplingLowClockFifthClassification (progression_iff)

theorem marked_sixth_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%1152=208 ↔ g=2 ∧ d=4 ∧ D=6 :=
  progression_iff (a:=4) (E:=6) (r:=13) (by decide) (by decide) (by decide)
    (by decide) (by decide) ou ov hg adm phase shape

theorem marked_seventh_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%1152=496 ↔ g=2 ∧ d=4 ∧ D=7 :=
  progression_iff (a:=4) (E:=7) (r:=31) (by decide) (by decide) (by decide)
    (by decide) (by decide) ou ov hg adm phase shape

theorem of_free {d D g u v : ℕ} (free : Free (2^d*u))
    (offNinth : (2^d*u)%4608≠3520) (offEighth : (2^d*u)%4608≠2368)
    (off1504 : (2^d*u)%2304≠1504) (off928 : (2^d*u)%2304≠928)
    (off208 : (2^d*u)%1152≠208) (off496 : (2^d*u)%1152≠496)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ (g=2 → d≤3) := by
  obtain ⟨profile,depth⟩ := TriplingLowClockFifthClassification.of_free
    free offNinth offEighth off1504 off928 ou ov hg adm phase shape
  refine ⟨profile,?_⟩
  intro clock
  by_contra! large
  have fourth : d=4 := by have := depth clock; omega
  rcases phase with p|p
  · exact off208 ((marked_sixth_iff ou ov hg adm (Or.inl p) shape).2 ⟨clock,fourth,by omega⟩)
  · exact off496 ((marked_seventh_iff ou ov hg adm (Or.inr p) shape).2 ⟨clock,fourth,by omega⟩)

#print axioms marked_sixth_iff
#print axioms marked_seventh_iff
#print axioms of_free

end CollatzConjecture.TriplingLowClockFourthClassification
