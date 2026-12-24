import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer17369
import Collatz.Community.Ledger.OneFamilyFundedIssuer17371
import Collatz.Community.Ledger.OneFamilyFundedIssuer17402
import Collatz.Community.Ledger.OneFamilyFundedIssuer17404
import Collatz.Community.Ledger.OneFamilyFundedIssuer17456
import Collatz.Community.Ledger.OneFamilyFundedIssuer17485
import Collatz.Community.Ledger.OneFamilyFundedIssuer17647
import Collatz.Community.Ledger.OneFamilyFundedIssuer17650
import Collatz.Community.Ledger.OneFamilyFundedIssuer17653
import Collatz.Community.Ledger.OneFamilyFundedIssuer17765
import Collatz.Community.Ledger.OneFamilyFundedIssuer17772
import Collatz.Community.Ledger.OneFamilyFundedIssuer17775

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded07 : List FundedRow := [
  ⟨⟨17369,OneFamilyFundedIssuer17369.filing17369,OneFamilyFundedIssuer17369.receipts17369,OneFamilyFundedIssuer17369.paths17369,OneFamilyFundedIssuer17369.checked17369⟩,by decide +kernel,by decide⟩,
  ⟨⟨17371,OneFamilyFundedIssuer17371.filing17371,OneFamilyFundedIssuer17371.receipts17371,OneFamilyFundedIssuer17371.paths17371,OneFamilyFundedIssuer17371.checked17371⟩,by decide +kernel,by decide⟩,
  ⟨⟨17402,OneFamilyFundedIssuer17402.filing17402,OneFamilyFundedIssuer17402.receipts17402,OneFamilyFundedIssuer17402.paths17402,OneFamilyFundedIssuer17402.checked17402⟩,by decide +kernel,by decide⟩,
  ⟨⟨17404,OneFamilyFundedIssuer17404.filing17404,OneFamilyFundedIssuer17404.receipts17404,OneFamilyFundedIssuer17404.paths17404,OneFamilyFundedIssuer17404.checked17404⟩,by decide +kernel,by decide⟩,
  ⟨⟨17456,OneFamilyFundedIssuer17456.filing17456,OneFamilyFundedIssuer17456.receipts17456,OneFamilyFundedIssuer17456.paths17456,OneFamilyFundedIssuer17456.checked17456⟩,by decide +kernel,by decide⟩,
  ⟨⟨17485,OneFamilyFundedIssuer17485.filing17485,OneFamilyFundedIssuer17485.receipts17485,OneFamilyFundedIssuer17485.paths17485,OneFamilyFundedIssuer17485.checked17485⟩,by decide +kernel,by decide⟩,
  ⟨⟨17647,OneFamilyFundedIssuer17647.filing17647,OneFamilyFundedIssuer17647.receipts17647,OneFamilyFundedIssuer17647.paths17647,OneFamilyFundedIssuer17647.checked17647⟩,by decide +kernel,by decide⟩,
  ⟨⟨17650,OneFamilyFundedIssuer17650.filing17650,OneFamilyFundedIssuer17650.receipts17650,OneFamilyFundedIssuer17650.paths17650,OneFamilyFundedIssuer17650.checked17650⟩,by decide +kernel,by decide⟩,
  ⟨⟨17653,OneFamilyFundedIssuer17653.filing17653,OneFamilyFundedIssuer17653.receipts17653,OneFamilyFundedIssuer17653.paths17653,OneFamilyFundedIssuer17653.checked17653⟩,by decide +kernel,by decide⟩,
  ⟨⟨17765,OneFamilyFundedIssuer17765.filing17765,OneFamilyFundedIssuer17765.receipts17765,OneFamilyFundedIssuer17765.paths17765,OneFamilyFundedIssuer17765.checked17765⟩,by decide +kernel,by decide⟩,
  ⟨⟨17772,OneFamilyFundedIssuer17772.filing17772,OneFamilyFundedIssuer17772.receipts17772,OneFamilyFundedIssuer17772.paths17772,OneFamilyFundedIssuer17772.checked17772⟩,by decide +kernel,by decide⟩,
  ⟨⟨17775,OneFamilyFundedIssuer17775.filing17775,OneFamilyFundedIssuer17775.receipts17775,OneFamilyFundedIssuer17775.paths17775,OneFamilyFundedIssuer17775.checked17775⟩,by decide +kernel,by decide⟩]
theorem funded07_roster : funded07.map (fun x => x.sectionData.id) = [17369, 17371, 17402, 17404, 17456, 17485, 17647, 17650, 17653, 17765, 17772, 17775] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
