import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer12394
import Collatz.Community.Ledger.OneFamilyFundedIssuer12427
import Collatz.Community.Ledger.OneFamilyFundedIssuer12430
import Collatz.Community.Ledger.OneFamilyFundedIssuer12578
import Collatz.Community.Ledger.OneFamilyFundedIssuer12842
import Collatz.Community.Ledger.OneFamilyFundedIssuer13460
import Collatz.Community.Ledger.OneFamilyFundedIssuer13686
import Collatz.Community.Ledger.OneFamilyFundedIssuer13693
import Collatz.Community.Ledger.OneFamilyFundedIssuer13735
import Collatz.Community.Ledger.OneFamilyFundedIssuer13765
import Collatz.Community.Ledger.OneFamilyFundedIssuer13773
import Collatz.Community.Ledger.OneFamilyFundedIssuer14031

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded02 : List FundedRow := [
  ⟨⟨12394,OneFamilyFundedIssuer12394.filing12394,OneFamilyFundedIssuer12394.receipts12394,OneFamilyFundedIssuer12394.paths12394,OneFamilyFundedIssuer12394.checked12394⟩,by decide +kernel,by decide⟩,
  ⟨⟨12427,OneFamilyFundedIssuer12427.filing12427,OneFamilyFundedIssuer12427.receipts12427,OneFamilyFundedIssuer12427.paths12427,OneFamilyFundedIssuer12427.checked12427⟩,by decide +kernel,by decide⟩,
  ⟨⟨12430,OneFamilyFundedIssuer12430.filing12430,OneFamilyFundedIssuer12430.receipts12430,OneFamilyFundedIssuer12430.paths12430,OneFamilyFundedIssuer12430.checked12430⟩,by decide +kernel,by decide⟩,
  ⟨⟨12578,OneFamilyFundedIssuer12578.filing12578,OneFamilyFundedIssuer12578.receipts12578,OneFamilyFundedIssuer12578.paths12578,OneFamilyFundedIssuer12578.checked12578⟩,by decide +kernel,by decide⟩,
  ⟨⟨12842,OneFamilyFundedIssuer12842.filing12842,OneFamilyFundedIssuer12842.receipts12842,OneFamilyFundedIssuer12842.paths12842,OneFamilyFundedIssuer12842.checked12842⟩,by decide +kernel,by decide⟩,
  ⟨⟨13460,OneFamilyFundedIssuer13460.filing13460,OneFamilyFundedIssuer13460.receipts13460,OneFamilyFundedIssuer13460.paths13460,OneFamilyFundedIssuer13460.checked13460⟩,by decide +kernel,by decide⟩,
  ⟨⟨13686,OneFamilyFundedIssuer13686.filing13686,OneFamilyFundedIssuer13686.receipts13686,OneFamilyFundedIssuer13686.paths13686,OneFamilyFundedIssuer13686.checked13686⟩,by decide +kernel,by decide⟩,
  ⟨⟨13693,OneFamilyFundedIssuer13693.filing13693,OneFamilyFundedIssuer13693.receipts13693,OneFamilyFundedIssuer13693.paths13693,OneFamilyFundedIssuer13693.checked13693⟩,by decide +kernel,by decide⟩,
  ⟨⟨13735,OneFamilyFundedIssuer13735.filing13735,OneFamilyFundedIssuer13735.receipts13735,OneFamilyFundedIssuer13735.paths13735,OneFamilyFundedIssuer13735.checked13735⟩,by decide +kernel,by decide⟩,
  ⟨⟨13765,OneFamilyFundedIssuer13765.filing13765,OneFamilyFundedIssuer13765.receipts13765,OneFamilyFundedIssuer13765.paths13765,OneFamilyFundedIssuer13765.checked13765⟩,by decide +kernel,by decide⟩,
  ⟨⟨13773,OneFamilyFundedIssuer13773.filing13773,OneFamilyFundedIssuer13773.receipts13773,OneFamilyFundedIssuer13773.paths13773,OneFamilyFundedIssuer13773.checked13773⟩,by decide +kernel,by decide⟩,
  ⟨⟨14031,OneFamilyFundedIssuer14031.filing14031,OneFamilyFundedIssuer14031.receipts14031,OneFamilyFundedIssuer14031.paths14031,OneFamilyFundedIssuer14031.checked14031⟩,by decide +kernel,by decide⟩]
theorem funded02_roster : funded02.map (fun x => x.sectionData.id) = [12394, 12427, 12430, 12578, 12842, 13460, 13686, 13693, 13735, 13765, 13773, 14031] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
