import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer16318
import Collatz.Community.Ledger.OneFamilyFundedIssuer16555
import Collatz.Community.Ledger.OneFamilyFundedIssuer16559
import Collatz.Community.Ledger.OneFamilyFundedIssuer16572
import Collatz.Community.Ledger.OneFamilyFundedIssuer16634
import Collatz.Community.Ledger.OneFamilyFundedIssuer16637
import Collatz.Community.Ledger.OneFamilyFundedIssuer16679
import Collatz.Community.Ledger.OneFamilyFundedIssuer16696
import Collatz.Community.Ledger.OneFamilyFundedIssuer16699
import Collatz.Community.Ledger.OneFamilyFundedIssuer16702
import Collatz.Community.Ledger.OneFamilyFundedIssuer16716
import Collatz.Community.Ledger.OneFamilyFundedIssuer16719

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded05 : List FundedRow := [
  ⟨⟨16318,OneFamilyFundedIssuer16318.filing16318,OneFamilyFundedIssuer16318.receipts16318,OneFamilyFundedIssuer16318.paths16318,OneFamilyFundedIssuer16318.checked16318⟩,by decide +kernel,by decide⟩,
  ⟨⟨16555,OneFamilyFundedIssuer16555.filing16555,OneFamilyFundedIssuer16555.receipts16555,OneFamilyFundedIssuer16555.paths16555,OneFamilyFundedIssuer16555.checked16555⟩,by decide +kernel,by decide⟩,
  ⟨⟨16559,OneFamilyFundedIssuer16559.filing16559,OneFamilyFundedIssuer16559.receipts16559,OneFamilyFundedIssuer16559.paths16559,OneFamilyFundedIssuer16559.checked16559⟩,by decide +kernel,by decide⟩,
  ⟨⟨16572,OneFamilyFundedIssuer16572.filing16572,OneFamilyFundedIssuer16572.receipts16572,OneFamilyFundedIssuer16572.paths16572,OneFamilyFundedIssuer16572.checked16572⟩,by decide +kernel,by decide⟩,
  ⟨⟨16634,OneFamilyFundedIssuer16634.filing16634,OneFamilyFundedIssuer16634.receipts16634,OneFamilyFundedIssuer16634.paths16634,OneFamilyFundedIssuer16634.checked16634⟩,by decide +kernel,by decide⟩,
  ⟨⟨16637,OneFamilyFundedIssuer16637.filing16637,OneFamilyFundedIssuer16637.receipts16637,OneFamilyFundedIssuer16637.paths16637,OneFamilyFundedIssuer16637.checked16637⟩,by decide +kernel,by decide⟩,
  ⟨⟨16679,OneFamilyFundedIssuer16679.filing16679,OneFamilyFundedIssuer16679.receipts16679,OneFamilyFundedIssuer16679.paths16679,OneFamilyFundedIssuer16679.checked16679⟩,by decide +kernel,by decide⟩,
  ⟨⟨16696,OneFamilyFundedIssuer16696.filing16696,OneFamilyFundedIssuer16696.receipts16696,OneFamilyFundedIssuer16696.paths16696,OneFamilyFundedIssuer16696.checked16696⟩,by decide +kernel,by decide⟩,
  ⟨⟨16699,OneFamilyFundedIssuer16699.filing16699,OneFamilyFundedIssuer16699.receipts16699,OneFamilyFundedIssuer16699.paths16699,OneFamilyFundedIssuer16699.checked16699⟩,by decide +kernel,by decide⟩,
  ⟨⟨16702,OneFamilyFundedIssuer16702.filing16702,OneFamilyFundedIssuer16702.receipts16702,OneFamilyFundedIssuer16702.paths16702,OneFamilyFundedIssuer16702.checked16702⟩,by decide +kernel,by decide⟩,
  ⟨⟨16716,OneFamilyFundedIssuer16716.filing16716,OneFamilyFundedIssuer16716.receipts16716,OneFamilyFundedIssuer16716.paths16716,OneFamilyFundedIssuer16716.checked16716⟩,by decide +kernel,by decide⟩,
  ⟨⟨16719,OneFamilyFundedIssuer16719.filing16719,OneFamilyFundedIssuer16719.receipts16719,OneFamilyFundedIssuer16719.paths16719,OneFamilyFundedIssuer16719.checked16719⟩,by decide +kernel,by decide⟩]
theorem funded05_roster : funded05.map (fun x => x.sectionData.id) = [16318, 16555, 16559, 16572, 16634, 16637, 16679, 16696, 16699, 16702, 16716, 16719] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
