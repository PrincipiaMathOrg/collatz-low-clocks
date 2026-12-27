import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows0
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows1
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows2
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows3
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows4
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows5
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows6
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows7
import Collatz.Community.Ledger.OneFamilySparseCofinal243Rows8
namespace CollatzConjecture.OneFamilySparseCofinal243
open OneFamilySparseCofinal243Ports
set_option maxRecDepth 100000

def portfolio : List Chart := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8
theorem all_valid : portfolio.all valid = true := by
  simp only [portfolio,List.all_append,valid0,valid1,valid2,valid3,valid4,valid5,valid6,valid7,valid8] <;> rfl

theorem all_prefixes : portfolio.map (fun a=>a.residue%243)=List.range 243 := by decide +kernel
#print axioms all_valid
#print axioms all_prefixes
end CollatzConjecture.OneFamilySparseCofinal243
