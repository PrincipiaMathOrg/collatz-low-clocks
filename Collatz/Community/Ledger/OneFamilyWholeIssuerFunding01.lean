import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer9902
import Collatz.Community.Ledger.OneFamilyFundedIssuer10066
import Collatz.Community.Ledger.OneFamilyFundedIssuer10348
import Collatz.Community.Ledger.OneFamilyFundedIssuer10600
import Collatz.Community.Ledger.OneFamilyFundedIssuer11063
import Collatz.Community.Ledger.OneFamilyFundedIssuer11074
import Collatz.Community.Ledger.OneFamilyFundedIssuer11136
import Collatz.Community.Ledger.OneFamilyFundedIssuer11174
import Collatz.Community.Ledger.OneFamilyFundedIssuer11577
import Collatz.Community.Ledger.OneFamilyFundedIssuer12341
import Collatz.Community.Ledger.OneFamilyFundedIssuer12389
import Collatz.Community.Ledger.OneFamilyFundedIssuer12391

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded01 : List FundedRow := [
  ⟨⟨9902,OneFamilyFundedIssuer9902.filing9902,OneFamilyFundedIssuer9902.receipts9902,OneFamilyFundedIssuer9902.paths9902,OneFamilyFundedIssuer9902.checked9902⟩,by decide +kernel,by decide⟩,
  ⟨⟨10066,OneFamilyFundedIssuer10066.filing10066,OneFamilyFundedIssuer10066.receipts10066,OneFamilyFundedIssuer10066.paths10066,OneFamilyFundedIssuer10066.checked10066⟩,by decide +kernel,by decide⟩,
  ⟨⟨10348,OneFamilyFundedIssuer10348.filing10348,OneFamilyFundedIssuer10348.receipts10348,OneFamilyFundedIssuer10348.paths10348,OneFamilyFundedIssuer10348.checked10348⟩,by decide +kernel,by decide⟩,
  ⟨⟨10600,OneFamilyFundedIssuer10600.filing10600,OneFamilyFundedIssuer10600.receipts10600,OneFamilyFundedIssuer10600.paths10600,OneFamilyFundedIssuer10600.checked10600⟩,by decide +kernel,by decide⟩,
  ⟨⟨11063,OneFamilyFundedIssuer11063.filing11063,OneFamilyFundedIssuer11063.receipts11063,OneFamilyFundedIssuer11063.paths11063,OneFamilyFundedIssuer11063.checked11063⟩,by decide +kernel,by decide⟩,
  ⟨⟨11074,OneFamilyFundedIssuer11074.filing11074,OneFamilyFundedIssuer11074.receipts11074,OneFamilyFundedIssuer11074.paths11074,OneFamilyFundedIssuer11074.checked11074⟩,by decide +kernel,by decide⟩,
  ⟨⟨11136,OneFamilyFundedIssuer11136.filing11136,OneFamilyFundedIssuer11136.receipts11136,OneFamilyFundedIssuer11136.paths11136,OneFamilyFundedIssuer11136.checked11136⟩,by decide +kernel,by decide⟩,
  ⟨⟨11174,OneFamilyFundedIssuer11174.filing11174,OneFamilyFundedIssuer11174.receipts11174,OneFamilyFundedIssuer11174.paths11174,OneFamilyFundedIssuer11174.checked11174⟩,by decide +kernel,by decide⟩,
  ⟨⟨11577,OneFamilyFundedIssuer11577.filing11577,OneFamilyFundedIssuer11577.receipts11577,OneFamilyFundedIssuer11577.paths11577,OneFamilyFundedIssuer11577.checked11577⟩,by decide +kernel,by decide⟩,
  ⟨⟨12341,OneFamilyFundedIssuer12341.filing12341,OneFamilyFundedIssuer12341.receipts12341,OneFamilyFundedIssuer12341.paths12341,OneFamilyFundedIssuer12341.checked12341⟩,by decide +kernel,by decide⟩,
  ⟨⟨12389,OneFamilyFundedIssuer12389.filing12389,OneFamilyFundedIssuer12389.receipts12389,OneFamilyFundedIssuer12389.paths12389,OneFamilyFundedIssuer12389.checked12389⟩,by decide +kernel,by decide⟩,
  ⟨⟨12391,OneFamilyFundedIssuer12391.filing12391,OneFamilyFundedIssuer12391.receipts12391,OneFamilyFundedIssuer12391.paths12391,OneFamilyFundedIssuer12391.checked12391⟩,by decide +kernel,by decide⟩]
theorem funded01_roster : funded01.map (fun x => x.sectionData.id) = [9902, 10066, 10348, 10600, 11063, 11074, 11136, 11174, 11577, 12341, 12389, 12391] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
