import Collatz.Community.Ledger.Row314Cell15ShieldsPage0
import Collatz.Community.Ledger.Row314Cell15ShieldsPage1
import Collatz.Community.Ledger.Row314Cell15ShieldsPage2
import Collatz.Community.Ledger.Row314Cell15ShieldsPage3

/-! # Shield for the 515 base rows of the last Middle cell-15 comparison (n-277884a2ed): assembly. -/

namespace CollatzConjecture.Row314Cell15Shields
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (Shield)
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

/-- The 515 table rows `(a,s)` of n-277884a2ed, in table order. -/
def rows : List (ℕ × ℕ) := rows0 ++ rows1 ++ rows2 ++ rows3

theorem rows_length : rows.length = 515 := by decide

theorem shield (r : ℕ × ℕ) (mem : r∈rows) (z : ℕ) : Shield (r.1+r.2*z) := by
  simp only [rows,List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact List.forall_iff_forall_mem.mp all0 r h z
  · exact List.forall_iff_forall_mem.mp all1 r h z
  · exact List.forall_iff_forall_mem.mp all2 r h z
  · exact List.forall_iff_forall_mem.mp all3 r h z

#print axioms shield
end CollatzConjecture.Row314Cell15Shields
