import Collatz.Community.Ledger.Zero81HeightThreeTable1
import Collatz.Community.Ledger.Zero81HeightThreeTable2
import Collatz.Community.Ledger.Zero81HeightThreeTable3
import Collatz.Community.Ledger.Zero81HeightThreeTable4
import Collatz.Community.Ledger.Zero81HeightThreeTable5
import Collatz.Community.Ledger.Zero81HeightThreeTable6
import Collatz.Community.Ledger.Zero81HeightThreeTable7
import Collatz.Community.Ledger.Zero81HeightThreeTable8
import Collatz.Community.Ledger.Zero81HeightThreeTable9
import Collatz.Community.Ledger.Zero81HeightThreeTable10
namespace CollatzConjecture.Zero81ClassBook
open Zero81HeightThreeCells
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
def rows := Zero81HeightThreeTable1.rows ++ Zero81HeightThreeTable2.rows ++ Zero81HeightThreeTable3.rows ++ Zero81HeightThreeTable4.rows ++ Zero81HeightThreeTable5.rows ++ Zero81HeightThreeTable6.rows ++ Zero81HeightThreeTable7.rows ++ Zero81HeightThreeTable8.rows ++ Zero81HeightThreeTable9.rows ++ Zero81HeightThreeTable10.rows
theorem verified : rows.all good=true := by simp only [rows,List.all_append,Zero81HeightThreeTable1.verified,Zero81HeightThreeTable2.verified,Zero81HeightThreeTable3.verified,Zero81HeightThreeTable4.verified,Zero81HeightThreeTable5.verified,Zero81HeightThreeTable6.verified,Zero81HeightThreeTable7.verified,Zero81HeightThreeTable8.verified,Zero81HeightThreeTable9.verified,Zero81HeightThreeTable10.verified,Bool.true_and]
def safeAt (c : ℕ) : Bool := decide (c%82944≠11035 ∧ c%248832∉[1819,11035,57115,66331,93979,158491,167707,176923,241435])
def digits (w : Cell) := (List.range 27).filter (fun j=>safeAt (C w j))
theorem totals : rows.length=932 ∧ (rows.map (fun w=>7625597484987/w.period)).sum=179300 := by decide +kernel
theorem successorDigits : (rows.map (fun w=>(digits w).length)).sum=20745 := by decide +kernel
theorem safeDigits {w : Cell} {j : ℕ} (hit : j∈digits w) (n : ℕ) (step : 248832∣w.dc*27) : safeAt (C w (j+27*n))=true := by
  have eq : C w (j+27*n)=C w j+248832*((w.dc*27/248832)*n) := by
    rw [show 248832*((w.dc*27/248832)*n)=w.dc*27*n by rw [←Nat.mul_assoc,Nat.mul_div_cancel' step]]
    unfold C;ring
  have r : C w (j+27*n) ≡ C w j [MOD 248832] := by rw [eq];exact Nat.add_mul_mod_self_left ..
  have h1 : C w (j+27*n)%82944=C w j%82944 := r.of_dvd (by decide : 82944∣248832)
  have h2 : C w (j+27*n)%248832=C w j%248832 := r
  unfold safeAt;rw [h1,h2];exact (List.mem_filter.mp hit).2
theorem period27 : rows.all (fun w=>decide (248832∣w.dc*27))=true := by decide +kernel
def accepts (k : ℕ) := rows.any (fun w=>k%w.stride==w.k)
theorem resolve {k : ℕ} (ok : accepts k=true) : ∃ w∈rows,good w=true ∧ 244+576*k=B w (k/w.stride) := by
  obtain ⟨w,mem,phase⟩:=List.any_eq_true.mp ok
  have split:=Nat.mod_add_div k w.stride
  rw [beq_iff_eq.mp phase] at split
  exact ⟨w,mem,List.all_eq_true.mp verified w mem,by rw [physical,split]⟩
#print axioms totals
#print axioms successorDigits
#print axioms safeDigits
#print axioms resolve
end CollatzConjecture.Zero81ClassBook
