import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer16721
import Collatz.Community.Ledger.OneFamilyFundedIssuer16909
import Collatz.Community.Ledger.OneFamilyFundedIssuer17068
import Collatz.Community.Ledger.OneFamilyFundedIssuer17072
import Collatz.Community.Ledger.OneFamilyFundedIssuer17184
import Collatz.Community.Ledger.OneFamilyFundedIssuer17186
import Collatz.Community.Ledger.OneFamilyFundedIssuer17214
import Collatz.Community.Ledger.OneFamilyFundedIssuer17218
import Collatz.Community.Ledger.OneFamilyFundedIssuer17220
import Collatz.Community.Ledger.OneFamilyFundedIssuer17222
import Collatz.Community.Ledger.OneFamilyFundedIssuer17336
import Collatz.Community.Ledger.OneFamilyFundedIssuer17339

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded06 : List FundedRow := [
  ⟨⟨16721,OneFamilyFundedIssuer16721.filing16721,OneFamilyFundedIssuer16721.receipts16721,OneFamilyFundedIssuer16721.paths16721,OneFamilyFundedIssuer16721.checked16721⟩,by decide +kernel,by decide⟩,
  ⟨⟨16909,OneFamilyFundedIssuer16909.filing16909,OneFamilyFundedIssuer16909.receipts16909,OneFamilyFundedIssuer16909.paths16909,OneFamilyFundedIssuer16909.checked16909⟩,by decide +kernel,by decide⟩,
  ⟨⟨17068,OneFamilyFundedIssuer17068.filing17068,OneFamilyFundedIssuer17068.receipts17068,OneFamilyFundedIssuer17068.paths17068,OneFamilyFundedIssuer17068.checked17068⟩,by decide +kernel,by decide⟩,
  ⟨⟨17072,OneFamilyFundedIssuer17072.filing17072,OneFamilyFundedIssuer17072.receipts17072,OneFamilyFundedIssuer17072.paths17072,OneFamilyFundedIssuer17072.checked17072⟩,by decide +kernel,by decide⟩,
  ⟨⟨17184,OneFamilyFundedIssuer17184.filing17184,OneFamilyFundedIssuer17184.receipts17184,OneFamilyFundedIssuer17184.paths17184,OneFamilyFundedIssuer17184.checked17184⟩,by decide +kernel,by decide⟩,
  ⟨⟨17186,OneFamilyFundedIssuer17186.filing17186,OneFamilyFundedIssuer17186.receipts17186,OneFamilyFundedIssuer17186.paths17186,OneFamilyFundedIssuer17186.checked17186⟩,by decide +kernel,by decide⟩,
  ⟨⟨17214,OneFamilyFundedIssuer17214.filing17214,OneFamilyFundedIssuer17214.receipts17214,OneFamilyFundedIssuer17214.paths17214,OneFamilyFundedIssuer17214.checked17214⟩,by decide +kernel,by decide⟩,
  ⟨⟨17218,OneFamilyFundedIssuer17218.filing17218,OneFamilyFundedIssuer17218.receipts17218,OneFamilyFundedIssuer17218.paths17218,OneFamilyFundedIssuer17218.checked17218⟩,by decide +kernel,by decide⟩,
  ⟨⟨17220,OneFamilyFundedIssuer17220.filing17220,OneFamilyFundedIssuer17220.receipts17220,OneFamilyFundedIssuer17220.paths17220,OneFamilyFundedIssuer17220.checked17220⟩,by decide +kernel,by decide⟩,
  ⟨⟨17222,OneFamilyFundedIssuer17222.filing17222,OneFamilyFundedIssuer17222.receipts17222,OneFamilyFundedIssuer17222.paths17222,OneFamilyFundedIssuer17222.checked17222⟩,by decide +kernel,by decide⟩,
  ⟨⟨17336,OneFamilyFundedIssuer17336.filing17336,OneFamilyFundedIssuer17336.receipts17336,OneFamilyFundedIssuer17336.paths17336,OneFamilyFundedIssuer17336.checked17336⟩,by decide +kernel,by decide⟩,
  ⟨⟨17339,OneFamilyFundedIssuer17339.filing17339,OneFamilyFundedIssuer17339.receipts17339,OneFamilyFundedIssuer17339.paths17339,OneFamilyFundedIssuer17339.checked17339⟩,by decide +kernel,by decide⟩]
theorem funded06_roster : funded06.map (fun x => x.sectionData.id) = [16721, 16909, 17068, 17072, 17184, 17186, 17214, 17218, 17220, 17222, 17336, 17339] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
