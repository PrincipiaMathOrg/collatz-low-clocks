import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer7380
import Collatz.Community.Ledger.OneFamilyFundedIssuer9863
import Collatz.Community.Ledger.OneFamilyFundedIssuer9866
import Collatz.Community.Ledger.OneFamilyFundedIssuer9875
import Collatz.Community.Ledger.OneFamilyFundedIssuer9878
import Collatz.Community.Ledger.OneFamilyFundedIssuer9881
import Collatz.Community.Ledger.OneFamilyFundedIssuer9884
import Collatz.Community.Ledger.OneFamilyFundedIssuer9887
import Collatz.Community.Ledger.OneFamilyFundedIssuer9890
import Collatz.Community.Ledger.OneFamilyFundedIssuer9893
import Collatz.Community.Ledger.OneFamilyFundedIssuer9896
import Collatz.Community.Ledger.OneFamilyFundedIssuer9899

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded00 : List FundedRow := [
  ⟨⟨7380,OneFamilyFundedIssuer7380.filing7380,OneFamilyFundedIssuer7380.receipts7380,OneFamilyFundedIssuer7380.paths7380,OneFamilyFundedIssuer7380.checked7380⟩,by decide +kernel,by decide⟩,
  ⟨⟨9863,OneFamilyFundedIssuer9863.filing9863,OneFamilyFundedIssuer9863.receipts9863,OneFamilyFundedIssuer9863.paths9863,OneFamilyFundedIssuer9863.checked9863⟩,by decide +kernel,by decide⟩,
  ⟨⟨9866,OneFamilyFundedIssuer9866.filing9866,OneFamilyFundedIssuer9866.receipts9866,OneFamilyFundedIssuer9866.paths9866,OneFamilyFundedIssuer9866.checked9866⟩,by decide +kernel,by decide⟩,
  ⟨⟨9875,OneFamilyFundedIssuer9875.filing9875,OneFamilyFundedIssuer9875.receipts9875,OneFamilyFundedIssuer9875.paths9875,OneFamilyFundedIssuer9875.checked9875⟩,by decide +kernel,by decide⟩,
  ⟨⟨9878,OneFamilyFundedIssuer9878.filing9878,OneFamilyFundedIssuer9878.receipts9878,OneFamilyFundedIssuer9878.paths9878,OneFamilyFundedIssuer9878.checked9878⟩,by decide +kernel,by decide⟩,
  ⟨⟨9881,OneFamilyFundedIssuer9881.filing9881,OneFamilyFundedIssuer9881.receipts9881,OneFamilyFundedIssuer9881.paths9881,OneFamilyFundedIssuer9881.checked9881⟩,by decide +kernel,by decide⟩,
  ⟨⟨9884,OneFamilyFundedIssuer9884.filing9884,OneFamilyFundedIssuer9884.receipts9884,OneFamilyFundedIssuer9884.paths9884,OneFamilyFundedIssuer9884.checked9884⟩,by decide +kernel,by decide⟩,
  ⟨⟨9887,OneFamilyFundedIssuer9887.filing9887,OneFamilyFundedIssuer9887.receipts9887,OneFamilyFundedIssuer9887.paths9887,OneFamilyFundedIssuer9887.checked9887⟩,by decide +kernel,by decide⟩,
  ⟨⟨9890,OneFamilyFundedIssuer9890.filing9890,OneFamilyFundedIssuer9890.receipts9890,OneFamilyFundedIssuer9890.paths9890,OneFamilyFundedIssuer9890.checked9890⟩,by decide +kernel,by decide⟩,
  ⟨⟨9893,OneFamilyFundedIssuer9893.filing9893,OneFamilyFundedIssuer9893.receipts9893,OneFamilyFundedIssuer9893.paths9893,OneFamilyFundedIssuer9893.checked9893⟩,by decide +kernel,by decide⟩,
  ⟨⟨9896,OneFamilyFundedIssuer9896.filing9896,OneFamilyFundedIssuer9896.receipts9896,OneFamilyFundedIssuer9896.paths9896,OneFamilyFundedIssuer9896.checked9896⟩,by decide +kernel,by decide⟩,
  ⟨⟨9899,OneFamilyFundedIssuer9899.filing9899,OneFamilyFundedIssuer9899.receipts9899,OneFamilyFundedIssuer9899.paths9899,OneFamilyFundedIssuer9899.checked9899⟩,by decide +kernel,by decide⟩]
theorem funded00_roster : funded00.map (fun x => x.sectionData.id) = [7380, 9863, 9866, 9875, 9878, 9881, 9884, 9887, 9890, 9893, 9896, 9899] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
