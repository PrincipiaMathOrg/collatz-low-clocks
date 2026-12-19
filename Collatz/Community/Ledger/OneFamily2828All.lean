import Collatz.Community.Ledger.OneFamily2828Data000
import Collatz.Community.Ledger.OneFamily2828Data059
import Collatz.Community.Ledger.OneFamily2828Data118
import Collatz.Community.Ledger.OneFamily2828Data177
import Collatz.Community.Ledger.OneFamily2828Data236
namespace CollatzConjecture.OneFamily2828Special
private theorem last177 : span 118 177 := merge 59 59 177 group177 group236
private theorem last118 : span 177 118 := merge 59 118 118 group118 last177
private theorem last59 : span 236 59 := merge 59 177 59 group59 last118
private theorem last0 : span 295 0 := merge 59 236 0 group0 last59
theorem all_pass (i : Fin 295) : OneFamilySourceCandidate.verify OneFamilySourceCandidate.accepts i.val=true :=
  (original_verifies i.val).trans (by simpa using get 295 0 i.val last0 i.isLt)
end CollatzConjecture.OneFamily2828Special
