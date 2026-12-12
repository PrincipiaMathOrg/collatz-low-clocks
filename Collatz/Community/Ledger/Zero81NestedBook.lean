import Collatz.Community.Ledger.Zero81NestedTable1
import Collatz.Community.Ledger.Zero81NestedTable2
import Collatz.Community.Ledger.Zero81NestedTable3
import Collatz.Community.Ledger.Zero81NestedTable4
import Collatz.Community.Ledger.Zero81NestedTable5
import Collatz.Community.Ledger.Zero81NestedTable6
import Collatz.Community.Ledger.Zero81NestedTable7
import Collatz.Community.Ledger.Zero81NestedTable8
import Collatz.Community.Ledger.Zero81NestedTable9
import Collatz.Community.Ledger.Zero81NestedTable10
import Collatz.Community.Ledger.Zero81ClassBook
namespace CollatzConjecture.Zero81NestedBook
open Zero81EncodedWords
set_option maxRecDepth 42000
set_option maxHeartbeats 6500000
def records := Zero81NestedTable1.records ++ Zero81NestedTable2.records ++ Zero81NestedTable3.records ++ Zero81NestedTable4.records ++ Zero81NestedTable5.records ++ Zero81NestedTable6.records ++ Zero81NestedTable7.records ++ Zero81NestedTable8.records ++ Zero81NestedTable9.records ++ Zero81NestedTable10.records
theorem verified : records.all recordOK=true := by simp only [records,List.all_append,Zero81NestedTable1.verified,Zero81NestedTable2.verified,Zero81NestedTable3.verified,Zero81NestedTable4.verified,Zero81NestedTable5.verified,Zero81NestedTable6.verified,Zero81NestedTable7.verified,Zero81NestedTable8.verified,Zero81NestedTable9.verified,Zero81NestedTable10.verified,Bool.true_and]
theorem source : records.map Prod.fst=Zero81ClassBook.rows := by simp only [records,List.map_append,Zero81NestedTable1.source,Zero81NestedTable2.source,Zero81NestedTable3.source,Zero81NestedTable4.source,Zero81NestedTable5.source,Zero81NestedTable6.source,Zero81NestedTable7.source,Zero81NestedTable8.source,Zero81NestedTable9.source,Zero81NestedTable10.source,Zero81ClassBook.rows]
theorem totals : records.length=932 ∧ (records.map (fun r=>r.2.length)).sum=1952 ∧ (records.map (fun r=>(kept r).length)).sum=24397 ∧ (records.filter (fun r=>(kept r).length==27)).length=712 := by decide +kernel
#print axioms verified
#print axioms source
#print axioms totals
end CollatzConjecture.Zero81NestedBook
