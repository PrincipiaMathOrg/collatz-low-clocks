import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeTree

/-! # The landed clock-three tree with the profile (3;6,8) also charged: chunks, part A

Every chunk `p_i` of `TriplingClockThreeTree` is re-checked by kernel evaluation against the list
`(9216,4672) :: TriplingClockThreeTree.banned`.  The class `4672 mod 9216` is exactly the admitted
parents of the physical profile `(g,d,D) = (3,6,8)` (`TriplingClockThreeSixEightClass.marked_iff`).
No word and no split of the landed tree changes: no gate of the landed cover lies in that class. -/

namespace CollatzConjecture.TriplingClockThreeSixEight
open TriplingChargedClassRank

set_option maxRecDepth 100000

theorem w2 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p2 2 2=true := by decide +kernel
theorem w6 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p6 3 16=true := by decide +kernel
theorem w8 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p8 11 48=true := by decide +kernel
theorem w12 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p12 27 864=true := by decide +kernel
theorem w14 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p14 315 2592=true := by decide +kernel
theorem w15 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p15 1179 2592=true := by decide +kernel
theorem w16 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p16 2043 2592=true := by decide +kernel
theorem w17 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p17 603 864=true := by decide +kernel
theorem w18 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p18 171 288=true := by decide +kernel
theorem w20 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p20 75 432=true := by decide +kernel
theorem w21 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p21 219 432=true := by decide +kernel
theorem w22 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p22 363 432=true := by decide +kernel
theorem w24 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p24 123 432=true := by decide +kernel
theorem w26 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p26 267 864=true := by decide +kernel
theorem w28 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p28 699 2592=true := by decide +kernel
theorem w29 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p29 1563 2592=true := by decide +kernel
theorem w30 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p30 2427 2592=true := by decide +kernel
theorem w31 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p31 411 432=true := by decide +kernel
theorem w34 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p34 43 432=true := by decide +kernel
theorem w35 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p35 187 432=true := by decide +kernel
theorem w36 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p36 331 432=true := by decide +kernel
theorem w37 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p37 91 144=true := by decide +kernel
theorem w38 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p38 139 144=true := by decide +kernel
theorem w43 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p43 7 432=true := by decide +kernel
theorem w44 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p44 151 432=true := by decide +kernel
theorem w45 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p45 295 432=true := by decide +kernel
theorem w46 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p46 55 144=true := by decide +kernel
theorem w47 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p47 103 144=true := by decide +kernel
theorem w48 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p48 23 48=true := by decide +kernel
theorem w49 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p49 39 48=true := by decide +kernel
theorem w55 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p55 15 2592=true := by decide +kernel
theorem w56 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p56 879 2592=true := by decide +kernel
theorem w57 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p57 1743 2592=true := by decide +kernel
theorem w58 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p58 303 864=true := by decide +kernel
theorem w59 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p59 591 864=true := by decide +kernel
theorem w62 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p62 159 1728=true := by decide +kernel

end CollatzConjecture.TriplingClockThreeSixEight
