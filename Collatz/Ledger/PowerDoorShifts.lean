import Collatz.Ledger.PowerDoorOrder

/-!
# A common translation reaching different cycles on every door family

The uniform theorem applies to arbitrary admissible centres. Here the
same parameter class works for all three doors and none of the two
signed centres of a pair land on the same cycle.
-/
namespace CollatzConjecture.PowerDoorShifts
open PowerCofactorJoins (left right turn)
open PowerCofactorRank (line X)
open PowerSignedLifts (Entry level need)
open PowerSignedEntry (Cycle atTime)
open PowerDoorOrder (rank change_center)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

variable {u t s b c m H : ℕ} {P : ℕ → Prop}

/-- A certificate at shift c applies at every u with the same low bits. -/
theorem translated (up : 0 < u) (bs : b ≤ 7) (sp : 63 ≤ s) (fp : 0 < m)
    (cp : 0 < c) (h : 2^H ∣ u+c)
    (f : Entry (19683*(2^s*(m*c)+b)-506) 0 (s+H))
    (g : Entry (3*(19683*(2^s*(m*c)+b)-506)+2) 1 (s+H))
    (i : Inv P) (l : Below rank P (line (2^s*(m*u)-b))) :
    Q P (line (2^s*(m*u)-b)) := by
  have big : 2^63 ≤ 2^s := Nat.pow_le_pow_right (by decide) sp
  have uc:=Nat.le_mul_of_pos_right (2^s) (Nat.mul_pos fp cp)
  have uu:=Nat.le_mul_of_pos_right (2^s) (Nat.mul_pos fp up)
  refine change_center f g ?_ (by unfold PowerSignedBudget.Native; omega) i l
  obtain ⟨w,e⟩:=h
  refine ⟨19683*m*w,?_⟩
  unfold X
  calc
    _ = 19683*(2^s*(m*u)+2^s*(m*c)) := by omega
    _ = 19683*(2^s*(m*(u+c))) := by rw [Nat.mul_add m,Nat.mul_add (2^s)]
    _ = _ := by rw [e,pow_add]; ring

private theorem certify {z a r p i : ℕ} (c : Cycle r p i)
    (h : atTime a m=r) (k : a ≤ H) (t : need r ≤ level H a p i m z) :
    Entry m z H := ⟨a,r,p,i,c,h,k,t⟩

theorem first (up : 0 < u) (h : 2^299 ∣ u+97) (i : Inv P)
    (l : Below rank P (left u)) : Q P (left u) := by
  rw [←one_mul u]
  refine translated (s:=65) (b:=7) (m:=1) up (by decide) (by decide)
    (by decide) (by decide) h ?_ ?_ i ?_
  · exact certify (a:=348) (r:=17) (p:=11) (i:=7) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact certify (a:=364) (r:=5) (p:=3) (i:=2) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · simpa [left,line] using l

theorem second (up : 0 < u) (h : 2^299 ∣ u+97) (i : Inv P)
    (l : Below rank P (right u)) : Q P (right u) := by
  rw [←one_mul u]
  refine translated (s:=65) (b:=3) (m:=1) up (by decide) (by decide)
    (by decide) (by decide) h ?_ ?_ i ?_
  · exact certify (a:=364) (r:=5) (p:=3) (i:=2) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact certify (a:=348) (r:=17) (p:=11) (i:=7) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · simpa [right,line] using l

theorem third (up : 0 < u) (h : 2^299 ∣ u+97) (i : Inv P)
    (l : Below rank P (turn u)) : Q P (turn u) := by
  refine translated (s:=63) (b:=7) (m:=9) up (by decide) (by decide)
    (by decide) (by decide) h ?_ ?_ i ?_
  · exact certify (a:=281) (r:=17) (p:=11) (i:=7) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact certify (a:=362) (r:=5) (p:=3) (i:=2) (by unfold PowerSignedEntry.Cycle; decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  · exact l

#print axioms translated
#print axioms first
#print axioms second
#print axioms third
end CollatzConjecture.PowerDoorShifts
