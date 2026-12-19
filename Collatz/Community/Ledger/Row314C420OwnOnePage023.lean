import Collatz.Community.Ledger.Row314C420OwnOneCore

namespace CollatzConjecture.Row314C420OwnOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
open private meet from Collatz.Community.Ledger.Row314CompSixCore
theorem ray2187_97 (z : ℕ) : CoveredAt (97+2187*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(97+2187*z)=55954+1259712*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=52) (j:=33) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=85) (j:=85) (by decide +kernel)
  have eq₂ : 55954+1259712*z=2575378+1259712*(z-2) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨2575378,1259712⟩) (clock:=6) (level:=8)
    (period:=1) (rs:=tickets2187_97) (unchanged (Accepted.book2187_97) (by decide +kernel))
    (by decide +kernel) (z-2) live notFoot below

theorem ray2187_826 (z : ℕ) : CoveredAt (826+2187*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(826+2187*z)=475858+1259712*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=26) (j:=26) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=61) (j:=118) (by decide +kernel)
  have eq₂ : 475858+1259712*z=2995282+1259712*(z-2) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨2995282,1259712⟩) (clock:=6) (level:=8)
    (period:=1) (rs:=tickets2187_826) (unchanged (Accepted.book2187_826) (by decide +kernel))
    (by decide +kernel) (z-2) live notFoot below

theorem ray2187_1555 (z : ℕ) : CoveredAt (1555+2187*z) := by
  intro P L ceiling fee included inv _ live notFoot below
  have eq₁ : 82+576*(1555+2187*z)=895762+1259712*z := by omega
  rw [eq₁] at live notFoot below ⊢
  by_cases first0 : z=0
  · subst z
    exact meet inv (i:=87) (j:=163) (by decide +kernel)
  by_cases first1 : z=1
  · subst z
    exact meet inv (i:=70) (j:=108) (by decide +kernel)
  have eq₂ : 895762+1259712*z=3415186+1259712*(z-2) := by omega
  rw [eq₂] at live notFoot below ⊢
  exact leaf included inv (f:=⟨3415186,1259712⟩) (clock:=6) (level:=8)
    (period:=1) (rs:=tickets2187_1555) (unchanged (Accepted.book2187_1555) (by decide +kernel))
    (by decide +kernel) (z-2) live notFoot below


end CollatzConjecture.Row314C420OwnOne
