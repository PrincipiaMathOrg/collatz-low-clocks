import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeTree

/-! # The landed clock-three tree with the profile (3;6,8) also charged: chunks, part B

Every chunk `p_i` of `TriplingClockThreeTree` is re-checked by kernel evaluation against the list
`(9216,4672) :: TriplingClockThreeTree.banned`.  The class `4672 mod 9216` is exactly the admitted
parents of the physical profile `(g,d,D) = (3,6,8)` (`TriplingClockThreeSixEightClass.marked_iff`).
No word and no split of the landed tree changes: no gate of the landed cover lies in that class. -/

namespace CollatzConjecture.TriplingClockThreeSixEight
open TriplingChargedClassRank

set_option maxRecDepth 100000

theorem w63 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p63 1023 1728=true := by decide +kernel
theorem w65 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p65 447 2592=true := by decide +kernel
theorem w66 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p66 1311 2592=true := by decide +kernel
theorem w67 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p67 2175 2592=true := by decide +kernel
theorem w69 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p69 735 2592=true := by decide +kernel
theorem w70 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p70 1599 2592=true := by decide +kernel
theorem w71 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p71 2463 2592=true := by decide +kernel
theorem w74 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p74 63 1296=true := by decide +kernel
theorem w75 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p75 495 1296=true := by decide +kernel
theorem w76 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p76 927 1296=true := by decide +kernel
theorem w78 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p78 207 864=true := by decide +kernel
theorem w80 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p80 639 1728=true := by decide +kernel
theorem w81 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p81 1503 1728=true := by decide +kernel
theorem w84 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p84 351 2592=true := by decide +kernel
theorem w86 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p86 1215 5184=true := by decide +kernel
theorem w87 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p87 3807 5184=true := by decide +kernel
theorem w88 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p88 2079 2592=true := by decide +kernel
theorem w89 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p89 783 864=true := by decide +kernel
theorem w91 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p91 111 288=true := by decide +kernel
theorem w93 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p93 255 864=true := by decide +kernel
theorem w94 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p94 543 864=true := by decide +kernel
theorem w95 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p95 831 864=true := by decide +kernel
theorem w97 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p97 31 144=true := by decide +kernel
theorem w101 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p101 79 2592=true := by decide +kernel
theorem w103 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p103 1375 5184=true := by decide +kernel
theorem w104 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p104 3967 5184=true := by decide +kernel
theorem w105 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p105 511 1296=true := by decide +kernel
theorem w106 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p106 943 1296=true := by decide +kernel
theorem w108 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p108 223 1296=true := by decide +kernel

end CollatzConjecture.TriplingClockThreeSixEight
