import Collatz.Community.Ledger.NineSingleLeaves1
import Collatz.Community.Ledger.NineSingleLeaves2
import Collatz.Community.Ledger.NineSingleLeaves3
import Collatz.Community.Ledger.NineSingleLeaves4
import Collatz.Community.Ledger.NineSingleLeaves5
import Collatz.Community.Ledger.NineSingleLeaves6
import Collatz.Community.Ledger.NineSingleLeaves7
import Collatz.Community.Ledger.NineSingleLeaves8
namespace CollatzConjecture.NineSingleCensus
open NineSingleTransfers NineSingleExponents
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
def rows := NineSingleLeaves1.rows ++ NineSingleLeaves2.rows ++ NineSingleLeaves3.rows ++ NineSingleLeaves4.rows ++ NineSingleLeaves5.rows ++ NineSingleLeaves6.rows ++ NineSingleLeaves7.rows ++ NineSingleLeaves8.rows
theorem verified : rows.all valid=true := by simp only [rows,List.all_append,NineSingleLeaves1.verified,NineSingleLeaves2.verified,NineSingleLeaves3.verified,NineSingleLeaves4.verified,NineSingleLeaves5.verified,NineSingleLeaves6.verified,NineSingleLeaves7.verified,NineSingleLeaves8.verified,Bool.true_and]
theorem totals : rows.length=662 ∧ (rows.map (fun w=>68630377364883/w.period)).sum=3487173248 ∧ rows.all (fun w=>decide (w.first%81=0 ∧ w.period%81=0 ∧ 68630377364883%w.period=0))=true := by decide +kernel
theorem exponent {w : Leaf} (mem : w∈rows) (u : ℕ) : ∃ n,2^(770+54*(w.first+w.period*u))=244+576*(w.r.k+w.r.stride*n)+12 := power (List.all_eq_true.mp verified w mem) u
#print axioms totals
#print axioms exponent
end CollatzConjecture.NineSingleCensus
