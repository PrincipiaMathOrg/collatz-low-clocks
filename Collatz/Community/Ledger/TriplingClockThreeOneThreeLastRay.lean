import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree

/-! A two-gate return on the deepest binary ray of the legacy Lane B frontier.
The two helpers are `8*n+2` and `(512*n+208)/27`. The wallet is `38*n`
and the return is `(n+1)/2`. The helper in class 46 mod 144 is excluded. -/
namespace CollatzConjecture.TriplingClockThreeOneThreeLastRay

open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe pay)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute

abbrev banned : List (ℕ × ℕ) := (144,46) :: TriplingClockThreeJointFourthTree.banned

def word : List ℕ := [
  2, 0, 0, 3, 0, 4, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 0, 0, 3, 3, 3, 3, 0, 0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 3, 0, 0, 3, 3, 3, 3, 3, 0, 3, 0, 3, 0, 0, 3, 0, 3, 0, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 5, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1]

def certificate : NCover := .word word

/-- Binary residue −1 at precision 44 and ternary residue −1153/512
at precision 6. Both prices use the original input. -/
theorem ray_checked : gSafe banned 38 38 certificate 4521191813414911 12824703626379264 = true := by
  decide +kernel

/-- This includes the entire original high-precision cylinder, before its refinements. -/
theorem original_checked : gSafe banned 38 38 certificate
    244838671916191050729783295 7146646609494406531041460224 = true := by
  decide +kernel

theorem ray_return :
    follow (pay banned (38*4521191813414911) (38*12824703626379264))
      (4521191813414911,12824703626379264) word = some (2260595906707456,6412351813189632) := by
  decide +kernel

#print axioms ray_checked
#print axioms original_checked
#print axioms ray_return
end CollatzConjecture.TriplingClockThreeOneThreeLastRay
