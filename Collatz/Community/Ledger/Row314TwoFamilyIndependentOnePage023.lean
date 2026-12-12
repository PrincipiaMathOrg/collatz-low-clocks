import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneCore
import Collatz.Community.Ledger.Row314IndependentOwnOneData023

namespace CollatzConjecture.Row314TwoFamilyIndependentOne
open Row314IndependentOwnOne
open Row314JointOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
theorem ray2187_97 (z : ℕ) : CoveredAt (97+2187*z) := by
  intro P L ceiling fee included inv _ live canPay below
  have begin : 82+576*(97+2187*z)=55954+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=33) (by decide +kernel)
  have start : 55954+1259712*z=1315666+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1315666,1259712⟩) (clock:=6) (level:=8) (period:=1)
    (rs:=replace2187_97) (.breplace2187_97) safe2187_97 check2187_97 (z-1) live canPay below

theorem ray2187_826 (z : ℕ) : CoveredAt (826+2187*z) := by
  intro P L ceiling fee included inv _ live canPay below
  have begin : 82+576*(826+2187*z)=475858+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  have start : 475858+1259712*z=1735570+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨1735570,1259712⟩) (clock:=6) (level:=8) (period:=1)
    (rs:=replace2187_826) (.breplace2187_826) safe2187_826 check2187_826 (z-1) live canPay below

theorem ray2187_1555 (z : ℕ) : CoveredAt (1555+2187*z) := by
  intro P L ceiling fee included inv _ live canPay below
  have begin : 82+576*(1555+2187*z)=895762+1259712*z := by omega
  rw [begin] at live canPay below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=163) (by decide +kernel)
  have start : 895762+1259712*z=2155474+1259712*(z-1) := by omega
  rw [start] at live canPay below ⊢
  exact leaf included inv (f:=⟨2155474,1259712⟩) (clock:=6) (level:=8) (period:=1)
    (rs:=replace2187_1555) (.breplace2187_1555) safe2187_1555 check2187_1555 (z-1) live canPay below

end CollatzConjecture.Row314TwoFamilyIndependentOne
