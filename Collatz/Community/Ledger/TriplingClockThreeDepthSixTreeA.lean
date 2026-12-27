import Collatz.Community.Ledger.TriplingClockThreeSixthsPatches

/-! Erichou identified the clock-three, depth-six class 4672 modulo 9216 as
requiring no changes to Sven's original 26-class tree. It also requires no changes
to the two clock-two depth-six repairs. Every chunk below is checked at the full
29-class list and at the original strict budget. -/
namespace CollatzConjecture.TriplingClockThreeDepthSixTree
open TriplingClockThreeSixthsTree (refresh)
open TriplingChargedClassRank (gSafe)
open TriplingLowClockTree (NCover)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev banned := (9216,4672)::(4608,2368)::(4608,3520)::TriplingClockThreeTree.banned
abbrev Free := TriplingChargedClassRank.Free banned
abbrev rank := TriplingChargedClassRank.rank banned

theorem free_iff {n : ℕ} : Free n ↔
    TriplingChargedClassRank.Free TriplingClockThreeTree.banned n ∧
    n%4608≠3520 ∧ n%4608≠2368 ∧ n%9216≠4672 := by
  simp [Free,banned,TriplingChargedClassRank.Free,and_comm,and_left_comm,and_assoc]

abbrev Checked (t : NCover) (a s : ℕ) := gSafe banned 38 38 (refresh t a s) a s=true

theorem pair {l r : NCover} {a s : ℕ} (hl : Checked l a (2*s))
    (hr : Checked r (a+s) (2*s)) : Checked (.two l r) a s :=
  TriplingChargedClassRank.two hl hr
theorem triple {l m r : NCover} {a s : ℕ} (hl : Checked l a (3*s))
    (hm : Checked m (a+s) (3*s)) (hr : Checked r (a+2*s) (3*s)) : Checked (.three l m r) a s :=
  TriplingChargedClassRank.three hl hm hr
theorem h2 : Checked TriplingClockThreeTree.p2 2 2 := by decide +kernel
private theorem h6 : Checked TriplingClockThreeTree.p6 3 16 := by decide +kernel
private theorem h8 : Checked TriplingClockThreeTree.p8 11 48 := by decide +kernel
private theorem h12 : Checked TriplingClockThreeTree.p12 27 864 := by decide +kernel
private theorem h14 : Checked TriplingClockThreeTree.p14 315 2592 := by decide +kernel
private theorem h15 : Checked TriplingClockThreeTree.p15 1179 2592 := by decide +kernel
private theorem h16 : Checked TriplingClockThreeTree.p16 2043 2592 := by decide +kernel
private theorem h13 : Checked TriplingClockThreeTree.p13 315 864 := triple h14 h15 h16
private theorem h17 : Checked TriplingClockThreeTree.p17 603 864 := by decide +kernel
private theorem h11 : Checked TriplingClockThreeTree.p11 27 288 := triple h12 h13 h17
private theorem h18 : Checked TriplingClockThreeTree.p18 171 288 := by decide +kernel
private theorem h10 : Checked TriplingClockThreeTree.p10 27 144 := pair h11 h18
private theorem h20 : Checked TriplingClockThreeTree.p20 75 432 := by decide +kernel
private theorem h21 : Checked TriplingClockThreeTree.p21 219 432 := by decide +kernel
private theorem h22 : Checked TriplingClockThreeTree.p22 363 432 := by decide +kernel
private theorem h19 : Checked TriplingClockThreeTree.p19 75 144 := triple h20 h21 h22
private theorem h24 : Checked TriplingClockThreeTree.p24 123 432 := by decide +kernel
private theorem h26 : Checked TriplingClockThreeTree.p26 267 864 := by decide +kernel
private theorem h28 : Checked TriplingClockThreeTree.p28 699 2592 := by decide +kernel
private theorem h29 : Checked TriplingClockThreeTree.p29 1563 2592 := by decide +kernel
private theorem h30 : Checked TriplingClockThreeTree.p30 2427 2592 := by decide +kernel
private theorem h27 : Checked TriplingClockThreeTree.p27 699 864 := triple h28 h29 h30
private theorem h25 : Checked TriplingClockThreeTree.p25 267 432 := pair h26 h27
private theorem h31 : Checked TriplingClockThreeTree.p31 411 432 := by decide +kernel
private theorem h23 : Checked TriplingClockThreeTree.p23 123 144 := triple h24 h25 h31
private theorem h9 : Checked TriplingClockThreeTree.p9 27 48 := triple h10 h19 h23
private theorem h34 : Checked TriplingClockThreeTree.p34 43 432 := by decide +kernel
private theorem h35 : Checked TriplingClockThreeTree.p35 187 432 := by decide +kernel
private theorem h36 : Checked TriplingClockThreeTree.p36 331 432 := by decide +kernel
private theorem h33 : Checked TriplingClockThreeTree.p33 43 144 := triple h34 h35 h36
private theorem h37 : Checked TriplingClockThreeTree.p37 91 144 := by decide +kernel
private theorem h38 : Checked TriplingClockThreeTree.p38 139 144 := by decide +kernel
private theorem h32 : Checked TriplingClockThreeTree.p32 43 48 := triple h33 h37 h38
private theorem h7 : Checked TriplingClockThreeTree.p7 11 16 := triple h8 h9 h32
theorem h5 : Checked TriplingClockThreeTree.p5 3 8 := pair h6 h7
private theorem h43 : Checked TriplingClockThreeTree.p43 7 432 := by decide +kernel
private theorem h44 : Checked TriplingClockThreeTree.p44 151 432 := by decide +kernel
private theorem h45 : Checked TriplingClockThreeTree.p45 295 432 := by decide +kernel
private theorem h42 : Checked TriplingClockThreeTree.p42 7 144 := triple h43 h44 h45
private theorem h46 : Checked TriplingClockThreeTree.p46 55 144 := by decide +kernel
private theorem h47 : Checked TriplingClockThreeTree.p47 103 144 := by decide +kernel
private theorem h41 : Checked TriplingClockThreeTree.p41 7 48 := triple h42 h46 h47
private theorem h48 : Checked TriplingClockThreeTree.p48 23 48 := by decide +kernel
private theorem h49 : Checked TriplingClockThreeTree.p49 39 48 := by decide +kernel
theorem h40 : Checked TriplingClockThreeTree.p40 7 16 := triple h41 h48 h49
private theorem h55 : Checked TriplingClockThreeTree.p55 15 2592 := by decide +kernel
private theorem h56 : Checked TriplingClockThreeTree.p56 879 2592 := by decide +kernel
private theorem h57 : Checked TriplingClockThreeTree.p57 1743 2592 := by decide +kernel
private theorem h54 : Checked TriplingClockThreeTree.p54 15 864 := triple h55 h56 h57
private theorem h58 : Checked TriplingClockThreeTree.p58 303 864 := by decide +kernel
private theorem h59 : Checked TriplingClockThreeTree.p59 591 864 := by decide +kernel
theorem h53 : Checked TriplingClockThreeTree.p53 15 288 := triple h54 h58 h59
theorem h62 : Checked TriplingClockThreeTree.p62 159 1728 := by decide +kernel

#print axioms h62
end CollatzConjecture.TriplingClockThreeDepthSixTree
