import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer16144
import Collatz.Community.Ledger.OneFamilyFundedIssuer16156
import Collatz.Community.Ledger.OneFamilyFundedIssuer16160
import Collatz.Community.Ledger.OneFamilyFundedIssuer16174
import Collatz.Community.Ledger.OneFamilyFundedIssuer16179
import Collatz.Community.Ledger.OneFamilyFundedIssuer16224
import Collatz.Community.Ledger.OneFamilyFundedIssuer16226
import Collatz.Community.Ledger.OneFamilyFundedIssuer16228
import Collatz.Community.Ledger.OneFamilyFundedIssuer16230
import Collatz.Community.Ledger.OneFamilyFundedIssuer16244
import Collatz.Community.Ledger.OneFamilyFundedIssuer16248
import Collatz.Community.Ledger.OneFamilyFundedIssuer16250

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded04 : List FundedRow := [
  ⟨⟨16144,OneFamilyFundedIssuer16144.filing16144,OneFamilyFundedIssuer16144.receipts16144,OneFamilyFundedIssuer16144.paths16144,OneFamilyFundedIssuer16144.checked16144⟩,by decide +kernel,by decide⟩,
  ⟨⟨16156,OneFamilyFundedIssuer16156.filing16156,OneFamilyFundedIssuer16156.receipts16156,OneFamilyFundedIssuer16156.paths16156,OneFamilyFundedIssuer16156.checked16156⟩,by decide +kernel,by decide⟩,
  ⟨⟨16160,OneFamilyFundedIssuer16160.filing16160,OneFamilyFundedIssuer16160.receipts16160,OneFamilyFundedIssuer16160.paths16160,OneFamilyFundedIssuer16160.checked16160⟩,by decide +kernel,by decide⟩,
  ⟨⟨16174,OneFamilyFundedIssuer16174.filing16174,OneFamilyFundedIssuer16174.receipts16174,OneFamilyFundedIssuer16174.paths16174,OneFamilyFundedIssuer16174.checked16174⟩,by decide +kernel,by decide⟩,
  ⟨⟨16179,OneFamilyFundedIssuer16179.filing16179,OneFamilyFundedIssuer16179.receipts16179,OneFamilyFundedIssuer16179.paths16179,OneFamilyFundedIssuer16179.checked16179⟩,by decide +kernel,by decide⟩,
  ⟨⟨16224,OneFamilyFundedIssuer16224.filing16224,OneFamilyFundedIssuer16224.receipts16224,OneFamilyFundedIssuer16224.paths16224,OneFamilyFundedIssuer16224.checked16224⟩,by decide +kernel,by decide⟩,
  ⟨⟨16226,OneFamilyFundedIssuer16226.filing16226,OneFamilyFundedIssuer16226.receipts16226,OneFamilyFundedIssuer16226.paths16226,OneFamilyFundedIssuer16226.checked16226⟩,by decide +kernel,by decide⟩,
  ⟨⟨16228,OneFamilyFundedIssuer16228.filing16228,OneFamilyFundedIssuer16228.receipts16228,OneFamilyFundedIssuer16228.paths16228,OneFamilyFundedIssuer16228.checked16228⟩,by decide +kernel,by decide⟩,
  ⟨⟨16230,OneFamilyFundedIssuer16230.filing16230,OneFamilyFundedIssuer16230.receipts16230,OneFamilyFundedIssuer16230.paths16230,OneFamilyFundedIssuer16230.checked16230⟩,by decide +kernel,by decide⟩,
  ⟨⟨16244,OneFamilyFundedIssuer16244.filing16244,OneFamilyFundedIssuer16244.receipts16244,OneFamilyFundedIssuer16244.paths16244,OneFamilyFundedIssuer16244.checked16244⟩,by decide +kernel,by decide⟩,
  ⟨⟨16248,OneFamilyFundedIssuer16248.filing16248,OneFamilyFundedIssuer16248.receipts16248,OneFamilyFundedIssuer16248.paths16248,OneFamilyFundedIssuer16248.checked16248⟩,by decide +kernel,by decide⟩,
  ⟨⟨16250,OneFamilyFundedIssuer16250.filing16250,OneFamilyFundedIssuer16250.receipts16250,OneFamilyFundedIssuer16250.paths16250,OneFamilyFundedIssuer16250.checked16250⟩,by decide +kernel,by decide⟩]
theorem funded04_roster : funded04.map (fun x => x.sectionData.id) = [16144, 16156, 16160, 16174, 16179, 16224, 16226, 16228, 16230, 16244, 16248, 16250] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
