import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree

/-! Replacement subtrees at the legacy 37-class mask.
The word and tree codes use the ledger's base-6 words and postfix decoder. -/
namespace CollatzConjecture.TriplingClockThreeOneThreeTailA

open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev banned : List (ℕ × ℕ) := (144,46) :: TriplingClockThreeJointFourthTree.banned

def words : Array ℕ := #[
0x684fbf72b00af3ea007187515adb30a6bdba30bcc51a086c4c3006958834862761e512a50c0a
]

def overrides : Array (ℕ × ℕ × ℕ) := #[
(588524922927629534756863,3267785372425425940119552,0xb),
(64612912404892456287469567,88230205055486500383227904,0xb)
]

def certificate (i : ℕ) : NCover :=
  TriplingChargedClassRank.tree (fun j => TriplingLowClockTree.unpack 400 words[j]!) 2 overrides[i]!.2.2

/-- Original cylinder with first term `588524922927629534756863` and stride `3267785372425425940119552`. -/
theorem checked0 : gSafe banned 38 38 (certificate 0) 588524922927629534756863 3267785372425425940119552 = true := by
  decide +kernel

/-- Original cylinder with first term `64612912404892456287469567` and stride `88230205055486500383227904`. -/
theorem checked1 : gSafe banned 38 38 (certificate 1) 64612912404892456287469567 88230205055486500383227904 = true := by
  decide +kernel

#print axioms checked0
#print axioms checked1
end CollatzConjecture.TriplingClockThreeOneThreeTailA
