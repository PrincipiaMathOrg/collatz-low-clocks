import Collatz.Community.Ledger.OneFamilyWholeIssuerOriginal
import Collatz.Community.Ledger.OneFamilyFundedIssuer14116
import Collatz.Community.Ledger.OneFamilyFundedIssuer14495
import Collatz.Community.Ledger.OneFamilyFundedIssuer14773
import Collatz.Community.Ledger.OneFamilyFundedIssuer14777
import Collatz.Community.Ledger.OneFamilyFundedIssuer15896
import Collatz.Community.Ledger.OneFamilyFundedIssuer16000
import Collatz.Community.Ledger.OneFamilyFundedIssuer16002
import Collatz.Community.Ledger.OneFamilyFundedIssuer16005
import Collatz.Community.Ledger.OneFamilyFundedIssuer16009
import Collatz.Community.Ledger.OneFamilyFundedIssuer16029
import Collatz.Community.Ledger.OneFamilyFundedIssuer16063
import Collatz.Community.Ledger.OneFamilyFundedIssuer16142

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def funded03 : List FundedRow := [
  ⟨⟨14116,OneFamilyFundedIssuer14116.filing14116,OneFamilyFundedIssuer14116.receipts14116,OneFamilyFundedIssuer14116.paths14116,OneFamilyFundedIssuer14116.checked14116⟩,by decide +kernel,by decide⟩,
  ⟨⟨14495,OneFamilyFundedIssuer14495.filing14495,OneFamilyFundedIssuer14495.receipts14495,OneFamilyFundedIssuer14495.paths14495,OneFamilyFundedIssuer14495.checked14495⟩,by decide +kernel,by decide⟩,
  ⟨⟨14773,OneFamilyFundedIssuer14773.filing14773,OneFamilyFundedIssuer14773.receipts14773,OneFamilyFundedIssuer14773.paths14773,OneFamilyFundedIssuer14773.checked14773⟩,by decide +kernel,by decide⟩,
  ⟨⟨14777,OneFamilyFundedIssuer14777.filing14777,OneFamilyFundedIssuer14777.receipts14777,OneFamilyFundedIssuer14777.paths14777,OneFamilyFundedIssuer14777.checked14777⟩,by decide +kernel,by decide⟩,
  ⟨⟨15896,OneFamilyFundedIssuer15896.filing15896,OneFamilyFundedIssuer15896.receipts15896,OneFamilyFundedIssuer15896.paths15896,OneFamilyFundedIssuer15896.checked15896⟩,by decide +kernel,by decide⟩,
  ⟨⟨16000,OneFamilyFundedIssuer16000.filing16000,OneFamilyFundedIssuer16000.receipts16000,OneFamilyFundedIssuer16000.paths16000,OneFamilyFundedIssuer16000.checked16000⟩,by decide +kernel,by decide⟩,
  ⟨⟨16002,OneFamilyFundedIssuer16002.filing16002,OneFamilyFundedIssuer16002.receipts16002,OneFamilyFundedIssuer16002.paths16002,OneFamilyFundedIssuer16002.checked16002⟩,by decide +kernel,by decide⟩,
  ⟨⟨16005,OneFamilyFundedIssuer16005.filing16005,OneFamilyFundedIssuer16005.receipts16005,OneFamilyFundedIssuer16005.paths16005,OneFamilyFundedIssuer16005.checked16005⟩,by decide +kernel,by decide⟩,
  ⟨⟨16009,OneFamilyFundedIssuer16009.filing16009,OneFamilyFundedIssuer16009.receipts16009,OneFamilyFundedIssuer16009.paths16009,OneFamilyFundedIssuer16009.checked16009⟩,by decide +kernel,by decide⟩,
  ⟨⟨16029,OneFamilyFundedIssuer16029.filing16029,OneFamilyFundedIssuer16029.receipts16029,OneFamilyFundedIssuer16029.paths16029,OneFamilyFundedIssuer16029.checked16029⟩,by decide +kernel,by decide⟩,
  ⟨⟨16063,OneFamilyFundedIssuer16063.filing16063,OneFamilyFundedIssuer16063.receipts16063,OneFamilyFundedIssuer16063.paths16063,OneFamilyFundedIssuer16063.checked16063⟩,by decide +kernel,by decide⟩,
  ⟨⟨16142,OneFamilyFundedIssuer16142.filing16142,OneFamilyFundedIssuer16142.receipts16142,OneFamilyFundedIssuer16142.paths16142,OneFamilyFundedIssuer16142.checked16142⟩,by decide +kernel,by decide⟩]
theorem funded03_roster : funded03.map (fun x => x.sectionData.id) = [14116, 14495, 14773, 14777, 15896, 16000, 16002, 16005, 16009, 16029, 16063, 16142] := rfl

end CollatzConjecture.OneFamilyOriginalIssuerSieve
