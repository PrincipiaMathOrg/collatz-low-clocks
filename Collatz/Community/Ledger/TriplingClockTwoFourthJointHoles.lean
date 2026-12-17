import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingClockTwoEight

namespace CollatzConjecture.TriplingClockTwoFourthJointHoles
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe Prices gSafe_sound)
abbrev marks := TriplingClockTwoEight.marks

/-- OOODDDGOOOHHIDIIIIDIDIRHOHODDIIIDDGOOHOOHHOHHHHHHIIII -/
def left : NCover := .word [2,2,2,0,0,0,4,2,2,2,1,1,3,0,3,3,3,3,0,3,0,3,5,1,2,1,2,0,0,3,3,3,0,0,4,2,2,1,2,2,1,1,2,1,1,1,1,1,1,3,3,3,3]
theorem left_checked : gSafe marks 38 38 left 37151359 53747712 = true := by decide +kernel
theorem left_sound {P : Nat → Prop} {V : Nat → Nat} {B : Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    (below : TriplingAgreementBelowWith V P B) (k : Nat)
    (budget : 38*(37151359+53747712*k) ≤ V B) :
    ∃ y, 0<y ∧ y<37151359+53747712*k ∧ (P (37151359+53747712*k) ↔ P y) := by
  obtain ⟨y,pos,smaller,label⟩ := gSafe_sound hp price below left 37151359 53747712 k left_checked budget
  exact ⟨y,pos,by omega,label⟩
#print axioms left_checked
#print axioms left_sound

/-- ODDIIDIDDIIDIIIIDDGOOHOOOOHHHHHHOHHHH -/
def right : NCover := .word [2,0,0,3,3,0,3,0,0,3,3,0,3,3,3,3,0,0,4,2,2,1,2,2,2,2,1,1,1,1,1,1,2,1,1,1,1]
theorem right_checked : gSafe marks 38 38 right 31851547 60466176 = true := by decide +kernel
theorem right_sound {P : Nat → Prop} {V : Nat → Nat} {B : Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    (below : TriplingAgreementBelowWith V P B) (k : Nat)
    (budget : 38*(31851547+60466176*k) ≤ V B) :
    ∃ y, 0<y ∧ y<31851547+60466176*k ∧ (P (31851547+60466176*k) ↔ P y) := by
  obtain ⟨y,pos,smaller,label⟩ := gSafe_sound hp price below right 31851547 60466176 k right_checked budget
  exact ⟨y,pos,by omega,label⟩
#print axioms right_checked
#print axioms right_sound
end CollatzConjecture.TriplingClockTwoFourthJointHoles
