import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer17788
import Collatz.Community.Ledger.OneFamilyFundedIssuer18072
import Collatz.Community.Ledger.OneFamilyFundedIssuer18253
import Collatz.Community.Ledger.OneFamilyFundedIssuer18255
import Collatz.Community.Ledger.OneFamilyFundedIssuer18259
import Collatz.Community.Ledger.OneFamilyFundedIssuer18276
import Collatz.Community.Ledger.OneFamilyFundedIssuer18303
import Collatz.Community.Ledger.OneFamilyFundedIssuer18305
import Collatz.Community.Ledger.OneFamilyFundedIssuer18376
import Collatz.Community.Ledger.OneFamilyFundedIssuer18381
import Collatz.Community.Ledger.OneFamilyFundedIssuer18491
import Collatz.Community.Ledger.OneFamilyFundedIssuer18615

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded08 : List FundedRow := [
  ⟨⟨17788,OneFamilyFundedIssuer17788.filing17788,OneFamilyFundedIssuer17788.receipts17788,OneFamilyFundedIssuer17788.paths17788,OneFamilyFundedIssuer17788.checked17788⟩,by decide +kernel,by decide⟩,
  ⟨⟨18072,OneFamilyFundedIssuer18072.filing18072,OneFamilyFundedIssuer18072.receipts18072,OneFamilyFundedIssuer18072.paths18072,OneFamilyFundedIssuer18072.checked18072⟩,by decide +kernel,by decide⟩,
  ⟨⟨18253,OneFamilyFundedIssuer18253.filing18253,OneFamilyFundedIssuer18253.receipts18253,OneFamilyFundedIssuer18253.paths18253,OneFamilyFundedIssuer18253.checked18253⟩,by decide +kernel,by decide⟩,
  ⟨⟨18255,OneFamilyFundedIssuer18255.filing18255,OneFamilyFundedIssuer18255.receipts18255,OneFamilyFundedIssuer18255.paths18255,OneFamilyFundedIssuer18255.checked18255⟩,by decide +kernel,by decide⟩,
  ⟨⟨18259,OneFamilyFundedIssuer18259.filing18259,OneFamilyFundedIssuer18259.receipts18259,OneFamilyFundedIssuer18259.paths18259,OneFamilyFundedIssuer18259.checked18259⟩,by decide +kernel,by decide⟩,
  ⟨⟨18276,OneFamilyFundedIssuer18276.filing18276,OneFamilyFundedIssuer18276.receipts18276,OneFamilyFundedIssuer18276.paths18276,OneFamilyFundedIssuer18276.checked18276⟩,by decide +kernel,by decide⟩,
  ⟨⟨18303,OneFamilyFundedIssuer18303.filing18303,OneFamilyFundedIssuer18303.receipts18303,OneFamilyFundedIssuer18303.paths18303,OneFamilyFundedIssuer18303.checked18303⟩,by decide +kernel,by decide⟩,
  ⟨⟨18305,OneFamilyFundedIssuer18305.filing18305,OneFamilyFundedIssuer18305.receipts18305,OneFamilyFundedIssuer18305.paths18305,OneFamilyFundedIssuer18305.checked18305⟩,by decide +kernel,by decide⟩,
  ⟨⟨18376,OneFamilyFundedIssuer18376.filing18376,OneFamilyFundedIssuer18376.receipts18376,OneFamilyFundedIssuer18376.paths18376,OneFamilyFundedIssuer18376.checked18376⟩,by decide +kernel,by decide⟩,
  ⟨⟨18381,OneFamilyFundedIssuer18381.filing18381,OneFamilyFundedIssuer18381.receipts18381,OneFamilyFundedIssuer18381.paths18381,OneFamilyFundedIssuer18381.checked18381⟩,by decide +kernel,by decide⟩,
  ⟨⟨18491,OneFamilyFundedIssuer18491.filing18491,OneFamilyFundedIssuer18491.receipts18491,OneFamilyFundedIssuer18491.paths18491,OneFamilyFundedIssuer18491.checked18491⟩,by decide +kernel,by decide⟩,
  ⟨⟨18615,OneFamilyFundedIssuer18615.filing18615,OneFamilyFundedIssuer18615.receipts18615,OneFamilyFundedIssuer18615.paths18615,OneFamilyFundedIssuer18615.checked18615⟩,by decide +kernel,by decide⟩]
theorem funded08_roster : funded08.map (fun x => x.sectionData.id) = [17788, 18072, 18253, 18255, 18259, 18276, 18303, 18305, 18376, 18381, 18491, 18615] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
