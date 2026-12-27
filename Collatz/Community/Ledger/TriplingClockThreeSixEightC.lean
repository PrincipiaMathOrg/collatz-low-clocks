import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeTree

/-! # The landed clock-three tree with the profile (3;6,8) also charged: chunks, part C

Every chunk `p_i` of `TriplingClockThreeTree` is re-checked by kernel evaluation against the list
`(9216,4672) :: TriplingClockThreeTree.banned`.  The class `4672 mod 9216` is exactly the admitted
parents of the physical profile `(g,d,D) = (3,6,8)` (`TriplingClockThreeSixEightClass.marked_iff`).
No word and no split of the landed tree changes: no gate of the landed cover lies in that class. -/

namespace CollatzConjecture.TriplingClockThreeSixEight
open TriplingChargedClassRank

set_option maxRecDepth 100000

theorem w109 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p109 655 1296=true := by decide +kernel
theorem w112 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p112 1087 5184=true := by decide +kernel
theorem w113 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p113 3679 5184=true := by decide +kernel
theorem w114 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p114 2383 2592=true := by decide +kernel
theorem w116 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p116 367 1296=true := by decide +kernel
theorem w119 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p119 799 5184=true := by decide +kernel
theorem w120 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p120 3391 5184=true := by decide +kernel
theorem w121 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p121 2095 2592=true := by decide +kernel
theorem w123 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p123 1231 2592=true := by decide +kernel
theorem w125 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p125 2527 5184=true := by decide +kernel
theorem w127 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p127 5119 10368=true := by decide +kernel
theorem w129 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p129 10303 20736=true := by decide +kernel
theorem w131 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p131 20671 41472=true := by decide +kernel
theorem w134 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p134 41407 165888=true := by decide +kernel
theorem w135 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p135 124351 165888=true := by decide +kernel
theorem w136 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p136 82879 82944=true := by decide +kernel
theorem w143 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p143 127 20736=true := by decide +kernel
theorem w145 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p145 10495 41472=true := by decide +kernel
theorem w147 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p147 31231 124416=true := by decide +kernel
theorem w148 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p148 72703 124416=true := by decide +kernel
theorem w149 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p149 114175 124416=true := by decide +kernel
theorem w150 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p150 5311 10368=true := by decide +kernel
theorem w151 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p151 2719 5184=true := by decide +kernel
theorem w152 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p152 991 2592=true := by decide +kernel
theorem w153 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p153 1855 2592=true := by decide +kernel
theorem w154 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p154 559 864=true := by decide +kernel
theorem w155 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p155 271 432=true := by decide +kernel
theorem w156 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p156 415 432=true := by decide +kernel
theorem w157 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p157 47 48=true := by decide +kernel
theorem w158 : gSafe ((9216,4672) :: TriplingClockThreeTree.banned) 38 38 TriplingClockThreeTree.p158 5 4=true := by decide +kernel

end CollatzConjecture.TriplingClockThreeSixEight
