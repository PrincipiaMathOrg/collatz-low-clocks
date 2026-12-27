import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer18663
import Collatz.Community.Ledger.OneFamilyFundedIssuer18667
import Collatz.Community.Ledger.OneFamilyFundedIssuer18717

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded09 : List FundedRow := [
  ⟨⟨18663,OneFamilyFundedIssuer18663.filing18663,OneFamilyFundedIssuer18663.receipts18663,OneFamilyFundedIssuer18663.paths18663,OneFamilyFundedIssuer18663.checked18663⟩,by decide +kernel,by decide⟩,
  ⟨⟨18667,OneFamilyFundedIssuer18667.filing18667,OneFamilyFundedIssuer18667.receipts18667,OneFamilyFundedIssuer18667.paths18667,OneFamilyFundedIssuer18667.checked18667⟩,by decide +kernel,by decide⟩,
  ⟨⟨18717,OneFamilyFundedIssuer18717.filing18717,OneFamilyFundedIssuer18717.receipts18717,OneFamilyFundedIssuer18717.paths18717,OneFamilyFundedIssuer18717.checked18717⟩,by decide +kernel,by decide⟩]
theorem funded09_roster : funded09.map (fun x => x.sectionData.id) = [18663, 18667, 18717] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
