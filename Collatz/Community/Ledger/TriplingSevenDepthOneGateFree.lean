import Collatz.Community.Ledger.TriplingClockSixOneThreeIntervalReplay

namespace CollatzConjecture.TriplingSevenDepthOneGateFree
open TriplingIntervalChargedExcept (Form value walk avoids)
open private walk_label from Collatz.Community.Ledger.TriplingIntervalChargedExcept
open TriplingClockSixOneThreeIntervalReplay (referenceRule)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ordinary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (w : List ℕ) (x y : Form) (h : walk (fun _ => false) x w = some y) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (fun _ _ _ h => by contradiction) w x y h

theorem comparison {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (interval : ∀ n, 0 < n → 38*n < W (3682+4608*k) → (P n ↔ P 1))
    (fee : 39331+49248*k ≤ W (3682+4608*k)) :
    P (3682+4608*k) ↔ P (9*(3682+4608*k)-1) := by
  have lo := ordinary hp k [1,2,1,2,1,1,1] (3682,4608) (259,324) (by decide)
  have hi := ordinary hp k [2,1,2,1,1,1,1,1,0,3,3] (33137,41472) (1035,1296) (by decide)
  change P (3682+4608*k) ↔ P (259+324*k) at lo
  change P (33137+41472*k) ↔ P (1035+1296*k) at hi
  rw [show 9*(3682+4608*k)-1=33137+41472*k by omega]
  exact lo.trans ((interval _ (by omega) (by omega)).trans
    ((interval (1035+1296*k) (by omega) (by omega)).symm.trans hi.symm))

def permitted (a s : ℕ) (x : Form) : Bool :=
  referenceRule.permit x && avoids x 4608 3682 &&
    decide (referenceRule.fee x*x.1 < 38*a ∧ referenceRule.fee x*x.2 ≤ 38*s)

private def repairWord : ℕ → List ℕ
  | 0 => [2,2,1,2,2,1,2,1]
  | 1 => [2,2,1,2,2,1,1]
  | 2 => [2,2,1,2,0,0,3,3,0,4,2,1,1,1,1,1,2,1,1]
  | _ => [2,2,1,2,2,1,1]

theorem part22Certificates :
    walk (permitted 1915 20736) (1915,20736) (repairWord 0) = some (1819,19683) ∧
    walk (permitted 7099 20736) (7099,20736) (repairWord 1) = some (4493,13122) ∧
    walk (permitted 12283 20736) (12283,20736) (repairWord 2) = some (11660,19683) ∧
    walk (permitted 17467 20736) (17467,20736) (repairWord 3) = some (11054,13122) := by decide

end CollatzConjecture.TriplingSevenDepthOneGateFree
